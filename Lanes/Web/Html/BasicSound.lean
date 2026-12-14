/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Html.Basic
import all Lanes.Web.Html.Basic

/-!
What a browser reads from a rendered page. `lex` is the HTML tokenizer in the states a page of
Lanes passes through: text with character references, start tags with double-quoted attribute
values, and end tags; anything else breaks it. `lex_render` proves that it reads every page
`render` writes, and reads it as the tree says (`tokens`): each character of a text as that
character, each attribute with the value it was given, through `safeUrl` for a URL attribute,
and each element with its tag. So text from anywhere stays text: it cannot open or close an
element, or end an attribute's value.

A browser also lowercases names, keeps the first of two attributes of one name, reads a carriage
return as a newline, and reads what is inside `title`, `textarea`, `noscript` and the other
elements of raw text as text, so an element inside one of them arrives as text.

`safeUrl_scheme` proves that the scheme a browser reads from what `safeUrl` returns, however it
treats blanks and controls, is one of `allowedSchemes`, or `about` for `blockedUrl`.
-/

@[expose] public section

namespace Lanes.Html

inductive Token where
  | char (c : Char)
  | start (tag : String) (attrs : List (String × Option String))
  | finish (tag : String)
  deriving DecidableEq, Repr

/-- The attribute as a browser reads it from `Attr.render`. -/
def Attr.token (a : Attr) : List (String × Option String) :=
  let name := safeName a.name
  if name.isEmpty || blockedAttr name || blockedAttrVal name a.value then []
  else [(name, a.value.map (Attr.shown name))]

mutual

def tokensText : Html → List Token
  | .text s => s.toList.map .char
  | .element .. => []
  | .raw .. => []
  | .fragment children => tokensTextAll children

def tokensTextAll : List Html → List Token
  | [] => []
  | node :: nodes => tokensText node ++ tokensTextAll nodes

def tokensGo (inForeign : Bool) : Html → List Token
  | .text s => s.toList.map .char
  | .element tag attrs children =>
    let tag := safeName tag
    let lo := tag.toLower
    let start := Token.start tag (attrs.flatMap Attr.token)
    if !isTagName tag then tokensAllGo inForeign children
    else if voidTags.contains lo then [start]
    else if rawTextTags.contains lo then [start, .finish tag]
    else if rcdataTags.contains lo then start :: tokensTextAll children ++ [.finish tag]
    else
      let childForeign := inForeign || foreignTags.contains lo
      start :: tokensAllGo childForeign children ++ [.finish tag]
  | .raw kind attrs body =>
    if inForeign then []
    else
      let tag := kind.name
      Token.start tag (attrs.flatMap Attr.token)
        :: (escapeRaw tag body).toList.map .char ++ [.finish tag]
  | .fragment children => tokensAllGo inForeign children

def tokensAllGo (inForeign : Bool) : List Html → List Token
  | [] => []
  | node :: nodes => tokensGo inForeign node ++ tokensAllGo inForeign nodes

end

def tokens (h : Html) : List Token := tokensGo false h

def tokensAll (hs : List Html) : List Token := tokensAllGo false hs

/-- The character a reference names, for the five `escape` writes. -/
private def charRef : List Char → Option Char
  | ['a', 'm', 'p'] => some '&'
  | ['l', 't'] => some '<'
  | ['g', 't'] => some '>'
  | ['q', 'u', 'o', 't'] => some '"'
  | ['#', '3', '9'] => some '\''
  | _ => none

inductive Lexer.Mode where
  | data
  | charRef (name : List Char)
  | tagOpen
  | tagName (name : List Char)
  | beforeAttr (tag : String) (attrs : List (String × Option String))
  | attrName (tag : String) (attrs : List (String × Option String)) (name : List Char)
  | beforeValue (tag : String) (attrs : List (String × Option String)) (name : String)
  | value (tag : String) (attrs : List (String × Option String)) (name : String)
      (value : List Char)
  | valueRef (tag : String) (attrs : List (String × Option String)) (name : String)
      (value ref : List Char)
  | afterValue (tag : String) (attrs : List (String × Option String))
  | endTagOpen
  | endTagName (name : List Char)
  | rawText (tag : String)
  | rawTextLt (tag : String)
  | rawTextBang (tag : String)
  | rawTextDash (tag : String)
  | rawTextEnd (tag : String) (seen : List Char)
  | broken

/-- Mode entered immediately after a start tag closes: HTML5 RAWTEXT for `rawTextTags`, `.data`
otherwise. -/
private def Lexer.afterStart (tag : String) : Lexer.Mode :=
  if rawTextTags.contains tag.toLower then .rawText tag.toLower else .data

structure Lexer where
  mode : Lexer.Mode
  out : List Token

@[no_expose] def Lexer.step (l : Lexer) (c : Char) : Lexer :=
  match l.mode with
  | .data =>
    if c = '<' then ⟨.tagOpen, l.out⟩
    else if c = '&' then ⟨.charRef [], l.out⟩
    else ⟨.data, l.out ++ [.char c]⟩
  | .charRef name =>
    if c = ';' then
      match Html.charRef name with
      | some d => ⟨.data, l.out ++ [.char d]⟩
      | none => ⟨.broken, l.out⟩
    else ⟨.charRef (name ++ [c]), l.out⟩
  | .tagOpen =>
    if c.isAlpha then ⟨.tagName [c], l.out⟩
    else if c = '/' then ⟨.endTagOpen, l.out⟩
    else ⟨.broken, l.out⟩
  | .tagName name =>
    if nameChar c then ⟨.tagName (name ++ [c]), l.out⟩
    else if c = ' ' then ⟨.beforeAttr (String.ofList name) [], l.out⟩
    else if c = '>' then
      let tag := String.ofList name
      ⟨afterStart tag, l.out ++ [.start tag []]⟩
    else ⟨.broken, l.out⟩
  | .beforeAttr tag attrs =>
    if nameChar c then ⟨.attrName tag attrs [c], l.out⟩
    else if c = '>' then ⟨afterStart tag, l.out ++ [.start tag attrs]⟩
    else ⟨.broken, l.out⟩
  | .attrName tag attrs name =>
    if nameChar c then ⟨.attrName tag attrs (name ++ [c]), l.out⟩
    else if c = '=' then ⟨.beforeValue tag attrs (String.ofList name), l.out⟩
    else if c = ' ' then ⟨.beforeAttr tag (attrs ++ [(String.ofList name, none)]), l.out⟩
    else if c = '>' then
      ⟨afterStart tag, l.out ++ [.start tag (attrs ++ [(String.ofList name, none)])]⟩
    else ⟨.broken, l.out⟩
  | .beforeValue tag attrs name =>
    if c = '"' then ⟨.value tag attrs name [], l.out⟩ else ⟨.broken, l.out⟩
  | .value tag attrs name value =>
    if c = '"' then ⟨.afterValue tag (attrs ++ [(name, some (String.ofList value))]), l.out⟩
    else if c = '&' then ⟨.valueRef tag attrs name value [], l.out⟩
    else ⟨.value tag attrs name (value ++ [c]), l.out⟩
  | .valueRef tag attrs name value ref =>
    if c = ';' then
      match Html.charRef ref with
      | some d => ⟨.value tag attrs name (value ++ [d]), l.out⟩
      | none => ⟨.broken, l.out⟩
    else ⟨.valueRef tag attrs name value (ref ++ [c]), l.out⟩
  | .afterValue tag attrs =>
    if c = ' ' then ⟨.beforeAttr tag attrs, l.out⟩
    else if c = '>' then ⟨afterStart tag, l.out ++ [.start tag attrs]⟩
    else ⟨.broken, l.out⟩
  | .endTagOpen =>
    if c.isAlpha then ⟨.endTagName [c], l.out⟩ else ⟨.broken, l.out⟩
  | .endTagName name =>
    if nameChar c then ⟨.endTagName (name ++ [c]), l.out⟩
    else if c = '>' then ⟨.data, l.out ++ [.finish (String.ofList name)]⟩
    else ⟨.broken, l.out⟩
  | .rawText tag =>
    if c = '<' then ⟨.rawTextLt tag, l.out⟩
    else ⟨.rawText tag, l.out ++ [.char c]⟩
  | .rawTextLt tag =>
    if c = '/' then ⟨.rawTextEnd tag [], l.out⟩
    else if c = '<' then ⟨.rawTextLt tag, l.out ++ [.char '<']⟩
    else if tag == "script" && c = '!' then ⟨.rawTextBang tag, l.out⟩
    else ⟨.rawText tag, l.out ++ [.char '<', .char c]⟩
  | .rawTextBang tag =>
    if c = '-' then ⟨.rawTextDash tag, l.out⟩
    else if c = '<' then ⟨.rawTextLt tag, l.out ++ [.char '<', .char '!']⟩
    else ⟨.rawText tag, l.out ++ [.char '<', .char '!', .char c]⟩
  | .rawTextDash tag =>
    if c = '-' then ⟨.broken, l.out⟩
    else if c = '<' then ⟨.rawTextLt tag, l.out ++ [.char '<', .char '!', .char '-']⟩
    else ⟨.rawText tag, l.out ++ [.char '<', .char '!', .char '-', .char c]⟩
  | .rawTextEnd tag seen =>
    if c.isAlpha then ⟨.rawTextEnd tag (seen ++ [c]), l.out⟩
    else if (String.ofList seen).toLower == tag then
      if c = '>' then ⟨.data, l.out ++ [.finish (String.ofList seen)]⟩
      else ⟨.broken, l.out⟩
    else if c = '<' then
      ⟨.rawTextLt tag, l.out ++ [.char '<', .char '/'] ++ seen.map .char⟩
    else
      ⟨.rawText tag, l.out ++ [.char '<', .char '/'] ++ seen.map .char ++ [.char c]⟩
  | .broken => ⟨.broken, l.out⟩

/-- The tokens a browser reads from `page`, or `none` if `page` leaves the states `Lexer.step`
knows or ends inside a tag or a reference. -/
def lex (page : String) : Option (List Token) :=
  match page.toList.foldl Lexer.step ⟨.data, []⟩ with
  | ⟨.data, out⟩ => some out
  | _ => none

private theorem foldl_escapeChar (c : Char) (out : List Token) :
    (escapeChar c).foldl Lexer.step ⟨.data, out⟩ = ⟨.data, out ++ [.char c]⟩ := by
  unfold escapeChar
  split <;> simp_all [Lexer.step, charRef]

private theorem foldl_escapeChar_value (c : Char) {tag attrs name value out} :
    (escapeChar c).foldl Lexer.step ⟨.value tag attrs name value, out⟩
      = ⟨.value tag attrs name (value ++ [c]), out⟩ := by
  unfold escapeChar
  split <;> simp_all [Lexer.step, charRef]

private theorem foldl_escape (s : String) (out : List Token) :
    (escape s).toList.foldl Lexer.step ⟨.data, out⟩ = ⟨.data, out ++ s.toList.map .char⟩ := by
  rw [escape_eq, String.toList_ofList]
  generalize s.toList = cs
  induction cs generalizing out with
  | nil => simp
  | cons c cs ih => simp [List.flatMap_cons, List.foldl_append, foldl_escapeChar, ih]

private theorem foldl_escape_value (s : String) {tag attrs name value out} :
    (escape s).toList.foldl Lexer.step ⟨.value tag attrs name value, out⟩
      = ⟨.value tag attrs name (value ++ s.toList), out⟩ := by
  rw [escape_eq, String.toList_ofList]
  generalize s.toList = cs
  induction cs generalizing value with
  | nil => simp
  | cons c cs ih => simp [List.flatMap_cons, List.foldl_append, foldl_escapeChar_value, ih]

theorem nameChar_safe {c : Char} (h : nameChar c) :
    c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '"' ∧ c ≠ '\'' ∧ c ≠ '=' ∧ c ≠ '/' ∧ c ≠ ' ' ∧ c ≠ '&' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact absurd h (by decide))

/-- A tag or attribute name holds only letters, digits, `-`, `_` and `:`, so it cannot end a tag,
start a value or carry markup. -/
theorem mem_safeName {name : String} {c : Char} (h : c ∈ (safeName name).toList) : nameChar c := by
  rw [safeName_eq, String.toList_ofList, List.mem_filter] at h
  exact h.2

private theorem foldl_tagName {cs : List Char} (h : ∀ c ∈ cs, nameChar c) {name out} :
    cs.foldl Lexer.step ⟨.tagName name, out⟩ = ⟨.tagName (name ++ cs), out⟩ := by
  induction cs generalizing name with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rw [show Lexer.step ⟨.tagName name, out⟩ c = ⟨.tagName (name ++ [c]), out⟩ by
      simp [Lexer.step, h c (by simp)], ih fun d hd => h d (by simp [hd])]
    simp

private theorem foldl_attrName {cs : List Char} (h : ∀ c ∈ cs, nameChar c) {tag attrs name out} :
    cs.foldl Lexer.step ⟨.attrName tag attrs name, out⟩ = ⟨.attrName tag attrs (name ++ cs), out⟩ := by
  induction cs generalizing name with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rw [show Lexer.step ⟨.attrName tag attrs name, out⟩ c = ⟨.attrName tag attrs (name ++ [c]), out⟩
      by simp [Lexer.step, h c (by simp)], ih fun d hd => h d (by simp [hd])]
    simp

private theorem foldl_endTagName {cs : List Char} (h : ∀ c ∈ cs, nameChar c) {name out} :
    cs.foldl Lexer.step ⟨.endTagName name, out⟩ = ⟨.endTagName (name ++ cs), out⟩ := by
  induction cs generalizing name with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rw [show Lexer.step ⟨.endTagName name, out⟩ c = ⟨.endTagName (name ++ [c]), out⟩ by
      simp [Lexer.step, h c (by simp)], ih fun d hd => h d (by simp [hd])]
    simp

/-- Where a start tag can end or take another attribute, with the tag and attributes it has. -/
private def inTag? : Lexer.Mode → Option (String × List (String × Option String))
  | .tagName name => some (String.ofList name, [])
  | .attrName tag attrs name => some (tag, attrs ++ [(String.ofList name, none)])
  | .afterValue tag attrs => some (tag, attrs)
  | _ => none

private theorem step_space {m : Lexer.Mode} {tag attrs out} (h : inTag? m = some (tag, attrs)) :
    Lexer.step ⟨m, out⟩ ' ' = ⟨.beforeAttr tag attrs, out⟩ := by
  cases m <;> simp_all [inTag?, Lexer.step, nameChar]

private theorem step_close {m : Lexer.Mode} {tag attrs out} (h : inTag? m = some (tag, attrs)) :
    Lexer.step ⟨m, out⟩ '>' = ⟨Lexer.afterStart tag, out ++ [.start tag attrs]⟩ := by
  cases m <;> simp_all [inTag?, Lexer.step, nameChar]

private theorem safeName_cons {name : String} (h : safeName name ≠ "") :
    ∃ c cs, (safeName name).toList = c :: cs ∧ nameChar c ∧ ∀ d ∈ cs, nameChar d := by
  cases hs : (safeName name).toList with
  | nil => exact absurd (String.toList_eq_nil_iff.mp hs) h
  | cons c cs =>
    have hmem := fun d (hd : d ∈ c :: cs) => mem_safeName (hs ▸ hd)
    exact ⟨c, cs, rfl, hmem c (by simp), fun d hd => hmem d (by simp [hd])⟩

private theorem Attr.render_eq_old (a : Attr) :
    a.render =
      let name := safeName a.name
      if name.isEmpty || blockedAttr name || blockedAttrVal name a.value then ""
      else
        match a.value with
        | some v => " " ++ name ++ "=\"" ++ escape (Attr.shown name v) ++ "\""
        | none => " " ++ name := by
  unfold Attr.render Attr.renderTo
  dsimp only
  split
  · rfl
  · cases a.value with
    | none =>
      apply String.ext
      simp
    | some v =>
      dsimp only
      rw [escapeTo_eq, escape_eq]
      apply String.ext
      simp [String.toList_push, List.append_assoc]

private theorem foldl_attr (a : Attr) {m : Lexer.Mode} {tag attrs out}
    (h : inTag? m = some (tag, attrs)) :
    ∃ m', inTag? m' = some (tag, attrs ++ a.token)
      ∧ a.render.toList.foldl Lexer.step ⟨m, out⟩ = ⟨m', out⟩ := by
  rw [Attr.render_eq_old]
  unfold Attr.token
  by_cases hn : safeName a.name = ""
  · exact ⟨m, by simp [hn, h], by simp [hn]⟩
  by_cases hb : blockedAttr (safeName a.name) = true
  · exact ⟨m, by simp [hb, h], by simp [hb]⟩
  by_cases hbv : blockedAttrVal (safeName a.name) a.value = true
  · exact ⟨m, by simp [hbv, h], by simp [hbv]⟩
  obtain ⟨c, cs, hcs, hc, hcs'⟩ := safeName_cons hn
  have hname : String.ofList (c :: cs) = safeName a.name := by
    rw [← hcs, String.ofList_toList]
  have hpre : (safeName a.name).toList.foldl Lexer.step (" ".toList.foldl Lexer.step ⟨m, out⟩)
      = ⟨.attrName tag attrs (c :: cs), out⟩ := by
    rw [show " ".toList = [' '] from rfl, List.foldl_cons, List.foldl_nil, step_space h, hcs,
      List.foldl_cons]
    simp [Lexer.step, hc, foldl_attrName hcs']
  have hn' : (safeName a.name).isEmpty = false := by simpa using hn
  have hb' : blockedAttr (safeName a.name) = false := by simpa using hb
  have hbv' : blockedAttrVal (safeName a.name) a.value = false := by simpa using hbv
  simp only [hn', hb', hbv', Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  cases a.value with
  | none =>
    refine ⟨.attrName tag attrs (c :: cs), by simp [inTag?, hname], ?_⟩
    rw [String.toList_append, List.foldl_append, hpre]
  | some v =>
    refine ⟨.afterValue tag (attrs ++ [(safeName a.name, some (Attr.shown (safeName a.name) v))]),
      by simp [inTag?], ?_⟩
    simp only [String.toList_append, List.foldl_append]
    rw [hpre]
    simp [Lexer.step, nameChar, foldl_escape_value, hname]

private theorem foldl_attrs (as : List Attr) {m : Lexer.Mode} {tag attrs out}
    (h : inTag? m = some (tag, attrs)) :
    ∃ m', inTag? m' = some (tag, attrs ++ as.flatMap Attr.token)
      ∧ (String.join (as.map Attr.render)).toList.foldl Lexer.step ⟨m, out⟩ = ⟨m', out⟩ := by
  induction as generalizing m attrs with
  | nil => exact ⟨m, by simp [h], by simp⟩
  | cons a as ih =>
    obtain ⟨m₁, h₁, e₁⟩ := foldl_attr a (out := out) h
    obtain ⟨m₂, h₂, e₂⟩ := ih h₁
    refine ⟨m₂, by simpa using h₂, ?_⟩
    simp only [String.toList_join, List.map_cons, List.flatMap_cons, List.foldl_append] at e₂ ⊢
    rw [e₁, e₂]

private theorem isTagName_cons {name : String} (h : isTagName (safeName name)) :
    ∃ c cs, (safeName name).toList = c :: cs ∧ c.isAlpha ∧ ∀ d ∈ cs, nameChar d := by
  cases hs : (safeName name).toList with
  | nil => simp [isTagName, hs] at h
  | cons c cs =>
    simp only [isTagName, hs, List.head?_cons, Option.any_some] at h
    exact ⟨c, cs, rfl, h, fun d hd => mem_safeName (hs ▸ List.mem_cons_of_mem c hd)⟩

private theorem foldl_start {tag : String} (as : List Attr) (h : isTagName (safeName tag)) (out) :
    (startTag (safeName tag) (String.join (as.map Attr.render))).toList.foldl Lexer.step
        ⟨.data, out⟩
      = ⟨Lexer.afterStart (safeName tag), out ++ [.start (safeName tag) (as.flatMap Attr.token)]⟩ := by
  obtain ⟨c, cs, hcs, hc, hcs'⟩ := isTagName_cons h
  have hname : String.ofList (c :: cs) = safeName tag := by rw [← hcs, String.ofList_toList]
  have hin : inTag? (.tagName (c :: cs)) = some (safeName tag, []) := by simp [inTag?, hname]
  obtain ⟨m, hm, e⟩ := foldl_attrs as (out := out) hin
  have hopen : (safeName tag).toList.foldl Lexer.step ("<".toList.foldl Lexer.step ⟨.data, out⟩)
      = ⟨.tagName (c :: cs), out⟩ := by
    simp [hcs, Lexer.step, hc, foldl_tagName hcs']
  simp only [startTag, String.toList_append, List.foldl_append]
  rw [hopen, e]
  simp [step_close hm]

private theorem foldl_finish {tag : String} (h : isTagName (safeName tag)) (out) :
    (endTag (safeName tag)).toList.foldl Lexer.step ⟨.data, out⟩
      = ⟨.data, out ++ [.finish (safeName tag)]⟩ := by
  obtain ⟨c, cs, hcs, hc, hcs'⟩ := isTagName_cons h
  have hname : String.ofList (c :: cs) = safeName tag := by rw [← hcs, String.ofList_toList]
  simp only [endTag, String.toList_append, List.foldl_append, hcs]
  simp [Lexer.step, hc, foldl_endTagName hcs', nameChar, hname]

private theorem isAlpha_toLower (c : Char) : c.toLower.isAlpha = c.isAlpha := by
  unfold Char.toLower
  split
  · rename_i h
    simp only [Char.isAlpha, Char.isUpper, Char.isLower, ge_iff_le] at h ⊢
    simp only [UInt32.le_iff_toNat_le] at h ⊢
    simp [UInt32.toNat_add] at h ⊢
    rw [Nat.mod_eq_of_lt (by omega)]
    have h₁ : 97 ≤ c.toNat + 32 ∧ c.toNat + 32 ≤ 122 := by omega
    simp [h₁, h.1, h.2]
  · rfl

private theorem isTagName_toLower (name : String) : isTagName name.toLower = isTagName name := by
  simp only [isTagName, String.toLower, String.toList_map, List.head?_map]
  cases name.toList.head? <;> simp [isAlpha_toLower]

private theorem foldl_rawTextEnd {cs : List Char} (h : ∀ c ∈ cs, c.isAlpha = true)
    {tag seen out} :
    cs.foldl Lexer.step ⟨.rawTextEnd tag seen, out⟩ = ⟨.rawTextEnd tag (seen ++ cs), out⟩ := by
  induction cs generalizing seen with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rw [show Lexer.step ⟨.rawTextEnd tag seen, out⟩ c = ⟨.rawTextEnd tag (seen ++ [c]), out⟩ by
      simp [Lexer.step, h c (by simp)], ih fun d hd => h d (by simp [hd])]
    simp

private theorem rawTextTags_alpha {t : String} (h : rawTextTags.contains t = true) :
    ∀ c ∈ t.toList, c.isAlpha = true := by
  have hall : ∀ s ∈ rawTextTags, ∀ c ∈ s.toList, c.isAlpha = true := by decide
  exact hall t (List.contains_iff_mem.mp h)

private theorem foldl_finish_raw {tag : String} (hraw : rawTextTags.contains tag.toLower = true)
    (out : List Token) :
    (endTag tag).toList.foldl Lexer.step ⟨.rawText tag.toLower, out⟩
      = ⟨.data, out ++ [.finish tag]⟩ := by
  have halpha : ∀ c ∈ tag.toList, c.isAlpha = true := by
    intro c hc
    have h1 := rawTextTags_alpha hraw c.toLower (by
      simp only [String.toLower, String.toList_map]
      exact List.mem_map_of_mem hc)
    rwa [isAlpha_toLower] at h1
  simp only [endTag, String.toList_append, List.foldl_append]
  have h1 : "</".toList.foldl Lexer.step ⟨.rawText tag.toLower, out⟩
      = ⟨.rawTextEnd tag.toLower [], out⟩ := by
    simp [Lexer.step]
  rw [h1, foldl_rawTextEnd halpha]
  simp [Lexer.step, String.ofList_toList]

private theorem matchesTagPrefix_append {tag pre suf : List Char}
    (h : matchesTagPrefix tag pre = true) : matchesTagPrefix tag (pre ++ suf) = true := by
  induction tag generalizing pre with
  | nil => rfl
  | cons t ts ih =>
    cases pre with
    | nil => simp [matchesTagPrefix] at h
    | cons c cs =>
      simp only [matchesTagPrefix, Bool.and_eq_true] at h
      simp only [List.cons_append, matchesTagPrefix, Bool.and_eq_true]
      exact ⟨h.1, ih h.2⟩

private theorem matchesTagPrefix_of_toLower_eq {tag : String} {seen : List Char}
    (h : (String.ofList seen).toLower = tag) : matchesTagPrefix tag.toList seen = true := by
  have hlist : seen.map Char.toLower = tag.toList := by
    have := congrArg String.toList h
    simpa [String.toLower, String.toList_map, String.toList_ofList] using this
  rw [← hlist]
  clear h hlist tag
  induction seen with
  | nil => rfl
  | cons c cs ih => simp [matchesTagPrefix, ih]

private theorem escapeRawChars_head? (tag : List Char) :
    ∀ (c : Char) (rest : List Char), (escapeRawChars tag (c :: rest)).head? = some c := by
  intro c rest
  rw [escapeRawChars.eq_def]
  dsimp only
  split
  · rename_i hc
    have hce : c = '<' := beq_iff_eq.mp hc
    subst hce
    cases rest with
    | nil => rfl
    | cons d r =>
      dsimp only
      split
      · rfl
      · split <;> rfl
  · rfl

private theorem matchesTagPrefix_escapeRawChars (rawTag : List Char) {pat : List Char}
    (hlt : '<' ∉ pat) :
    ∀ (cs : List Char), matchesTagPrefix pat (escapeRawChars rawTag cs) = matchesTagPrefix pat cs := by
  induction pat with
  | nil => intro cs; rfl
  | cons t ts ih =>
    have ht : t ≠ '<' := fun h => hlt (h ▸ List.mem_cons_self)
    have hts : '<' ∉ ts := fun h => hlt (List.mem_cons_of_mem t h)
    intro cs
    cases cs with
    | nil => rw [escapeRawChars.eq_def]
    | cons c rest =>
      by_cases hc : c = '<'
      · subst hc
        have hhead := escapeRawChars_head? rawTag '<' rest
        cases he : escapeRawChars rawTag ('<' :: rest) with
        | nil => simp [he] at hhead
        | cons x xs =>
          simp only [he, List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          have hne : ('<' == t) = false := beq_false_of_ne ht.symm
          simp [matchesTagPrefix, hne]
      · have hceq : (c == '<') = false := beq_false_of_ne hc
        rw [escapeRawChars.eq_def]
        simp only [hceq, Bool.false_eq_true, ↓reduceIte, matchesTagPrefix]
        rw [ih hts rest]

private def NoCloseTag (tag cs : List Char) : Prop :=
  ∀ pre suf, cs = pre ++ '<' :: '/' :: suf → matchesTagPrefix tag suf = false

private theorem noCloseTag_tail {tag : List Char} {c : Char} {cs : List Char}
    (h : NoCloseTag tag (c :: cs)) : NoCloseTag tag cs := fun pre suf heq =>
  h (c :: pre) suf (by simp [heq])

private theorem noCloseTag_escapeRawChars {tag : List Char} (hlt : '<' ∉ tag) :
    ∀ cs : List Char, NoCloseTag tag (escapeRawChars tag cs) := by
  intro cs
  match cs with
  | [] =>
    rw [escapeRawChars.eq_def]
    intro pre suf h
    cases pre <;> simp at h
  | c :: rest =>
    rw [escapeRawChars.eq_def]
    dsimp only
    split
    · rename_i hc
      cases rest with
      | nil =>
        intro pre suf h
        cases pre with
        | nil => simp at h
        | cons p ps => cases ps <;> simp at h
      | cons d r =>
        dsimp only
        split
        · rename_i hmatch
          have ihr := noCloseTag_escapeRawChars hlt r
          intro pre suf h
          cases pre with
          | nil => simp at h
          | cons p1 pre1 =>
            cases pre1 with
            | nil => simp at h
            | cons p2 pre2 =>
              cases pre2 with
              | nil => simp at h
              | cons p3 pre3 =>
                simp only [List.cons_append, List.cons.injEq] at h
                exact ihr pre3 suf h.2.2.2
        · rename_i hnomatch
          split
          · have ihr := noCloseTag_escapeRawChars hlt r
            intro pre suf h
            cases pre with
            | nil => simp at h
            | cons p1 pre1 =>
              cases pre1 with
              | nil => simp at h
              | cons p2 pre2 =>
                cases pre2 with
                | nil => simp at h
                | cons p3 pre3 =>
                  simp only [List.cons_append, List.cons.injEq] at h
                  exact ihr pre3 suf h.2.2.2
          · have ihdr := noCloseTag_escapeRawChars hlt (d :: r)
            intro pre suf h
            cases pre with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at h
              have hhead := escapeRawChars_head? tag d r
              rw [h.2] at hhead
              simp only [List.head?_cons, Option.some.injEq] at hhead
              subst hhead
              have hdeq : ('/' == '<') = false := by decide
              rw [escapeRawChars.eq_def] at h
              simp only [hdeq, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
              have hm : matchesTagPrefix tag r = false := by
                simp only [beq_self_eq_true, Bool.true_and, Bool.not_eq_true] at hnomatch
                exact hnomatch
              rw [← h.2.2, matchesTagPrefix_escapeRawChars tag hlt]
              exact hm
            | cons p ps =>
              simp only [List.cons_append, List.cons.injEq] at h
              exact ihdr ps suf h.2
    · rename_i hnc
      have hne : c ≠ '<' := fun heq => hnc (beq_iff_eq.mpr heq)
      have ihr := noCloseTag_escapeRawChars hlt rest
      intro pre suf h
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        exact absurd h.1 hne
      | cons p ps =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact ihr ps suf h.2

private def NoCommentOpen (cs : List Char) : Prop :=
  ∀ pre suf, cs ≠ pre ++ '<' :: '!' :: '-' :: '-' :: suf

private theorem noCommentOpen_tail {c : Char} {cs : List Char}
    (h : NoCommentOpen (c :: cs)) : NoCommentOpen cs := fun pre suf heq =>
  h (c :: pre) suf (by simp [heq])

private theorem noCommentOpen_escapeRawChars (tag : List Char) :
    ∀ cs : List Char, NoCommentOpen (escapeRawChars tag cs) := by
  intro cs
  match cs with
  | [] =>
    rw [escapeRawChars.eq_def]
    intro pre suf h
    cases pre <;> simp at h
  | c :: rest =>
    rw [escapeRawChars.eq_def]
    dsimp only
    split
    · cases rest with
      | nil =>
        intro pre suf h
        cases pre with
        | nil => simp at h
        | cons p ps => cases ps <;> simp at h
      | cons d r =>
        dsimp only
        split
        · have ihr := noCommentOpen_escapeRawChars tag r
          intro pre suf h
          cases pre with
          | nil => simp at h
          | cons p1 pre1 =>
            cases pre1 with
            | nil => simp at h
            | cons p2 pre2 =>
              cases pre2 with
              | nil => simp at h
              | cons p3 pre3 =>
                simp only [List.cons_append, List.cons.injEq] at h
                exact ihr pre3 suf h.2.2.2
        · split
          · have ihr := noCommentOpen_escapeRawChars tag r
            intro pre suf h
            cases pre with
            | nil => simp at h
            | cons p1 pre1 =>
              cases pre1 with
              | nil => simp at h
              | cons p2 pre2 =>
                cases pre2 with
                | nil => simp at h
                | cons p3 pre3 =>
                  simp only [List.cons_append, List.cons.injEq] at h
                  exact ihr pre3 suf h.2.2.2
          · rename_i hnotcomment
            have ihdr := noCommentOpen_escapeRawChars tag (d :: r)
            intro pre suf h
            cases pre with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at h
              have hd := escapeRawChars_head? tag d r
              rw [h.2] at hd
              simp only [List.head?_cons, Option.some.injEq] at hd
              subst hd
              have hbang : ('!' == '<') = false := by decide
              have h1 := h.2
              rw [escapeRawChars.eq_def] at h1
              simp only [hbang, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h1
              have hr1 := h1.2
              cases r with
              | nil => rw [escapeRawChars.eq_def] at hr1; simp at hr1
              | cons e1 r1 =>
                have he1 := escapeRawChars_head? tag e1 r1
                rw [hr1] at he1
                simp only [List.head?_cons, Option.some.injEq] at he1
                subst he1
                have hdash : ('-' == '<') = false := by decide
                rw [escapeRawChars.eq_def] at hr1
                simp only [hdash, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at hr1
                have hr2 := hr1.2
                cases r1 with
                | nil => rw [escapeRawChars.eq_def] at hr2; simp at hr2
                | cons e2 r2 =>
                  have he2 := escapeRawChars_head? tag e2 r2
                  rw [hr2] at he2
                  simp only [List.head?_cons, Option.some.injEq] at he2
                  subst he2
                  exact hnotcomment (by simp [isCommentOpen])
            | cons p ps =>
              simp only [List.cons_append, List.cons.injEq] at h
              exact ihdr ps suf h.2
    · rename_i hnc
      have hne : c ≠ '<' := fun heq => hnc (beq_iff_eq.mpr heq)
      have ihr := noCommentOpen_escapeRawChars tag rest
      intro pre suf h
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        exact absurd h.1 hne
      | cons p ps =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact ihr ps suf h.2

/-- Escaped raw-text content contains no `<!--` substring, so `<script>` content never enters
HTML5's script-data-escaped state. -/
theorem escapeRaw_no_comment_open (tag s : String) :
    ∀ pre suf, (escapeRaw tag s).toList ≠ pre ++ ['<', '!', '-', '-'] ++ suf := by
  intro pre suf
  rw [escapeRaw_eq, String.toList_ofList]
  simpa [List.append_assoc] using noCommentOpen_escapeRawChars tag.toList s.toList pre suf

private def rawPending (tag : String) : Lexer.Mode → Option (List Char)
  | .rawText t => if t = tag then some [] else none
  | .rawTextLt t => if t = tag then some ['<'] else none
  | .rawTextBang t => if t = tag then some ['<', '!'] else none
  | .rawTextDash t => if t = tag then some ['<', '!', '-'] else none
  | .rawTextEnd t seen =>
    if t = tag ∧ ¬matchesTagPrefix tag.toList seen then some ('<' :: '/' :: seen) else none
  | _ => none

private theorem foldl_rawBody {tag : String} (hne : tag ≠ "") :
    ∀ (cs : List Char) {m : Lexer.Mode} {pend : List Char} {out : List Token},
      rawPending tag m = some pend →
      NoCloseTag tag.toList (pend ++ cs) →
      NoCommentOpen (pend ++ cs) →
      ∃ m' pend' out',
        cs.foldl Lexer.step ⟨m, out⟩ = ⟨m', out'⟩ ∧
        rawPending tag m' = some pend' ∧
        out' ++ pend'.map .char = out ++ (pend ++ cs).map .char
  | [], m, pend, out, hm, _, _ => ⟨m, pend, out, rfl, hm, by simp⟩
  | c :: cs, m, pend, out, hm, hno, hnc => by
    cases m with
    | rawText t =>
      simp only [rawPending] at hm
      split at hm
      · rename_i ht; subst ht
        simp only [Option.some.injEq] at hm; subst hm
        by_cases hc : c = '<'
        · subst hc
          have hm' : rawPending t (.rawTextLt t) = some ['<'] := by simp [rawPending]
          obtain ⟨m', pend', out', hstep, hm'', hout⟩ :=
            foldl_rawBody hne cs (out := out) hm' (by simpa using hno) (by simpa using hnc)
          exact ⟨m', pend', out', by simp [Lexer.step, hstep], hm'', by simpa using hout⟩
        · have hm' : rawPending t (.rawText t) = some [] := by simp [rawPending]
          have hno' : NoCloseTag t.toList ([] ++ cs) := by
            simpa using noCloseTag_tail (by simpa using hno)
          have hnc' : NoCommentOpen ([] ++ cs) := by
            simpa using noCommentOpen_tail (by simpa using hnc)
          obtain ⟨m', pend', out', hstep, hm'', hout⟩ :=
            foldl_rawBody hne cs (out := out ++ [.char c]) hm' hno' hnc'
          exact ⟨m', pend', out', by simp [Lexer.step, hc, hstep], hm'',
            by simpa [List.append_assoc] using hout⟩
      · simp at hm
    | rawTextLt t =>
      simp only [rawPending] at hm
      split at hm
      · rename_i ht; subst ht
        simp only [Option.some.injEq] at hm; subst hm
        by_cases hc1 : c = '/'
        · subst hc1
          have hnm : ¬matchesTagPrefix t.toList [] := by
            cases ht : t.toList with
            | nil => exact absurd (String.toList_eq_nil_iff.mp ht) hne
            | cons _ _ => simp [matchesTagPrefix]
          have hm' : rawPending t (.rawTextEnd t []) = some ['<', '/'] := by
            simp [rawPending, hnm]
          obtain ⟨m', pend', out', hstep, hm'', hout⟩ :=
            foldl_rawBody hne cs (out := out) hm' (by simpa using hno) (by simpa using hnc)
          exact ⟨m', pend', out', by simp [Lexer.step, hstep], hm'', by simpa using hout⟩
        · by_cases hc2 : c = '<'
          · subst hc2
            have hm' : rawPending t (.rawTextLt t) = some ['<'] := by simp [rawPending]
            have hno' : NoCloseTag t.toList (['<'] ++ cs) := by
              simpa using noCloseTag_tail (by simpa using hno)
            have hnc' : NoCommentOpen (['<'] ++ cs) := by
              simpa using noCommentOpen_tail (by simpa using hnc)
            obtain ⟨m', pend', out', hstep, hm'', hout⟩ :=
              foldl_rawBody hne cs (out := out ++ [.char '<']) hm' hno' hnc'
            exact ⟨m', pend', out', by simp [Lexer.step, hc1, hstep], hm'',
              by simpa [List.append_assoc] using hout⟩
          · by_cases hscr : t = "script" ∧ c = '!'
            · rcases hscr with ⟨hts, hcb⟩
              subst hcb
              have hm' : rawPending t (.rawTextBang t) = some ['<', '!'] := by simp [rawPending]
              obtain ⟨m', pend', out', hstep, hm'', hout⟩ :=
                foldl_rawBody hne cs (out := out) hm' (by simpa using hno) (by simpa using hnc)
              have htsb : (t == "script") = true := beq_iff_eq.mpr hts
              exact ⟨m', pend', out', by simp [Lexer.step, hc1, hc2, htsb, hstep], hm'',
                by simpa using hout⟩
            · have hm' : rawPending t (.rawText t) = some [] := by simp [rawPending]
              have hno' : NoCloseTag t.toList ([] ++ cs) := by
                simpa using noCloseTag_tail (noCloseTag_tail (by simpa using hno))
              have hnc' : NoCommentOpen ([] ++ cs) := by
                simpa using noCommentOpen_tail (noCommentOpen_tail (by simpa using hnc))
              obtain ⟨m', pend', out', hstep, hm'', hout⟩ :=
                foldl_rawBody hne cs (out := out ++ [.char '<', .char c]) hm' hno' hnc'
              have hnotscr : ((t == "script") && decide (c = '!')) = false := by
                cases htb : (t == "script")
                · rfl
                · have hte : t = "script" := beq_iff_eq.mp htb
                  have hneBang : c ≠ '!' := fun hb => hscr ⟨hte, hb⟩
                  simp [hneBang]
              exact ⟨m', pend', out', by simp [Lexer.step, hc1, hc2, hnotscr, hstep], hm'',
                by simpa [List.append_assoc] using hout⟩
      · simp at hm
    | rawTextBang t =>
      simp only [rawPending] at hm
      split at hm
      · rename_i ht; subst ht
        simp only [Option.some.injEq] at hm; subst hm
        by_cases hc1 : c = '-'
        · subst hc1
          have hm' : rawPending t (.rawTextDash t) = some ['<', '!', '-'] := by simp [rawPending]
          obtain ⟨m', pend', out', hstep, hm'', hout⟩ :=
            foldl_rawBody hne cs (out := out) hm' (by simpa using hno) (by simpa using hnc)
          exact ⟨m', pend', out', by simp [Lexer.step, hstep], hm'', by simpa using hout⟩
        · by_cases hc2 : c = '<'
          · subst hc2
            have hm' : rawPending t (.rawTextLt t) = some ['<'] := by simp [rawPending]
            have hno' : NoCloseTag t.toList (['<'] ++ cs) := by
              simpa using noCloseTag_tail (noCloseTag_tail (by simpa using hno))
            have hnc' : NoCommentOpen (['<'] ++ cs) := by
              simpa using noCommentOpen_tail (noCommentOpen_tail (by simpa using hnc))
            obtain ⟨m', pend', out', hstep, hm'', hout⟩ :=
              foldl_rawBody hne cs (out := out ++ [.char '<', .char '!']) hm' hno' hnc'
            exact ⟨m', pend', out', by simp [Lexer.step, hc1, hstep], hm'',
              by simpa [List.append_assoc] using hout⟩
          · have hm' : rawPending t (.rawText t) = some [] := by simp [rawPending]
            have hno' : NoCloseTag t.toList ([] ++ cs) := by
              simpa using noCloseTag_tail (noCloseTag_tail (noCloseTag_tail (by simpa using hno)))
            have hnc' : NoCommentOpen ([] ++ cs) := by
              simpa using noCommentOpen_tail (noCommentOpen_tail (noCommentOpen_tail (by simpa using hnc)))
            obtain ⟨m', pend', out', hstep, hm'', hout⟩ :=
              foldl_rawBody hne cs (out := out ++ [.char '<', .char '!', .char c]) hm' hno' hnc'
            exact ⟨m', pend', out', by simp [Lexer.step, hc1, hc2, hstep], hm'',
              by simpa [List.append_assoc] using hout⟩
      · simp at hm
    | rawTextDash t =>
      simp only [rawPending] at hm
      split at hm
      · rename_i ht; subst ht
        simp only [Option.some.injEq] at hm; subst hm
        by_cases hc1 : c = '-'
        · subst hc1
          exact absurd (rfl : ['<', '!', '-'] ++ ('-' :: cs) = [] ++ '<' :: '!' :: '-' :: '-' :: cs)
            (hnc [] cs)
        · by_cases hc2 : c = '<'
          · subst hc2
            have hm' : rawPending t (.rawTextLt t) = some ['<'] := by simp [rawPending]
            have hno' : NoCloseTag t.toList (['<'] ++ cs) := by
              simpa using noCloseTag_tail (noCloseTag_tail (noCloseTag_tail (by simpa using hno)))
            have hnc' : NoCommentOpen (['<'] ++ cs) := by
              simpa using noCommentOpen_tail (noCommentOpen_tail (noCommentOpen_tail (by simpa using hnc)))
            obtain ⟨m', pend', out', hstep, hm'', hout⟩ :=
              foldl_rawBody hne cs (out := out ++ [.char '<', .char '!', .char '-']) hm' hno' hnc'
            exact ⟨m', pend', out', by simp [Lexer.step, hc1, hstep], hm'',
              by simpa [List.append_assoc] using hout⟩
          · have hm' : rawPending t (.rawText t) = some [] := by simp [rawPending]
            have hno' : NoCloseTag t.toList ([] ++ cs) := by
              simpa using noCloseTag_tail (noCloseTag_tail (noCloseTag_tail (noCloseTag_tail (by simpa using hno))))
            have hnc' : NoCommentOpen ([] ++ cs) := by
              simpa using noCommentOpen_tail (noCommentOpen_tail (noCommentOpen_tail (noCommentOpen_tail (by simpa using hnc))))
            obtain ⟨m', pend', out', hstep, hm'', hout⟩ :=
              foldl_rawBody hne cs (out := out ++ [.char '<', .char '!', .char '-', .char c]) hm' hno' hnc'
            exact ⟨m', pend', out', by simp [Lexer.step, hc1, hc2, hstep], hm'',
              by simpa [List.append_assoc] using hout⟩
      · simp at hm
    | rawTextEnd t seen =>
      simp only [rawPending] at hm
      split at hm
      · rename_i hts
        obtain ⟨ht, hnm⟩ := hts
        subst ht
        simp only [Option.some.injEq] at hm; subst hm
        by_cases ha : c.isAlpha = true
        · have hnm' : ¬matchesTagPrefix t.toList (seen ++ [c]) := by
            intro hm1
            have hm2 := matchesTagPrefix_append (suf := cs) hm1
            have hbad := hno [] ((seen ++ [c]) ++ cs) (by simp [List.append_assoc])
            rw [hm2] at hbad
            cases hbad
          have hm' : rawPending t (.rawTextEnd t (seen ++ [c])) = some ('<' :: '/' :: (seen ++ [c])) := by
            simp [rawPending, hnm']
          obtain ⟨m', pend', out', hstep, hm'', hout⟩ :=
            foldl_rawBody hne cs (out := out) hm'
              (by simpa [List.append_assoc] using hno)
              (by simpa [List.append_assoc] using hnc)
          exact ⟨m', pend', out', by simp [Lexer.step, ha, hstep], hm'',
            by simpa [List.append_assoc] using hout⟩
        · have hneTag : ((String.ofList seen).toLower == t) = false := by
            apply beq_false_of_ne
            intro heq
            exact hnm (matchesTagPrefix_of_toLower_eq heq)
          have hnoTail : NoCloseTag t.toList (c :: cs) := by
            intro pre suf heq
            exact hno ('<' :: '/' :: seen ++ pre) suf (by simp [heq, List.append_assoc])
          have hncTail : NoCommentOpen (c :: cs) := by
            intro pre suf heq
            exact hnc ('<' :: '/' :: seen ++ pre) suf (by simp [heq, List.append_assoc])
          by_cases hc : c = '<'
          · subst hc
            have hm' : rawPending t (.rawTextLt t) = some ['<'] := by simp [rawPending]
            obtain ⟨m', pend', out', hstep, hm'', hout⟩ :=
              foldl_rawBody hne cs (out := out ++ [.char '<', .char '/'] ++ seen.map .char)
                hm' (by simpa using hnoTail) (by simpa using hncTail)
            exact ⟨m', pend', out',
              by simpa [Lexer.step, ha, hneTag, List.append_assoc] using hstep,
              hm'', by simpa [List.append_assoc] using hout⟩
          · have hm' : rawPending t (.rawText t) = some [] := by simp [rawPending]
            obtain ⟨m', pend', out', hstep, hm'', hout⟩ :=
              foldl_rawBody hne cs
                (out := out ++ [.char '<', .char '/'] ++ seen.map .char ++ [.char c])
                hm' (by simpa using noCloseTag_tail hnoTail) (by simpa using noCommentOpen_tail hncTail)
            exact ⟨m', pend', out',
              by simpa [Lexer.step, ha, hneTag, hc, List.append_assoc] using hstep,
              hm'', by simpa [List.append_assoc] using hout⟩
      · simp at hm
    | _ => simp [rawPending] at hm

private theorem step_lt_of_rawPending {tag : String} {m : Lexer.Mode} {pend : List Char}
    {out : List Token} (hm : rawPending tag m = some pend) :
    Lexer.step ⟨m, out⟩ '<' = ⟨.rawTextLt tag, out ++ pend.map .char⟩ := by
  cases m with
  | rawText t =>
    simp only [rawPending] at hm
    split at hm
    · rename_i ht; subst ht; simp only [Option.some.injEq] at hm; subst hm
      simp [Lexer.step]
    · simp at hm
  | rawTextLt t =>
    simp only [rawPending] at hm
    split at hm
    · rename_i ht; subst ht; simp only [Option.some.injEq] at hm; subst hm
      simp [Lexer.step]
    · simp at hm
  | rawTextBang t =>
    simp only [rawPending] at hm
    split at hm
    · rename_i ht; subst ht; simp only [Option.some.injEq] at hm; subst hm
      simp [Lexer.step]
    · simp at hm
  | rawTextDash t =>
    simp only [rawPending] at hm
    split at hm
    · rename_i ht; subst ht; simp only [Option.some.injEq] at hm; subst hm
      simp [Lexer.step]
    · simp at hm
  | rawTextEnd t seen =>
    simp only [rawPending] at hm
    split at hm
    · rename_i hts
      obtain ⟨ht, hnm⟩ := hts
      subst ht
      simp only [Option.some.injEq] at hm; subst hm
      have hneTag : ((String.ofList seen).toLower == t) = false :=
        beq_false_of_ne fun heq => hnm (matchesTagPrefix_of_toLower_eq heq)
      simp [Lexer.step, hneTag]
    · simp at hm
  | _ => simp [rawPending] at hm

private theorem foldl_raw_node (kind : RawTag) (attrs : List Attr) (body : String)
    (out : List Token) :
    (renderGo false (.raw kind attrs body)).toList.foldl Lexer.step ⟨.data, out⟩
      = ⟨.data, out ++ tokensGo false (.raw kind attrs body)⟩ := by
  have hsafe : safeName kind.name = kind.name := by
    rw [safeName_eq]
    cases kind <;> decide
  have hlo : kind.name.toLower = kind.name := by
    apply String.ext
    rw [String.toLower, String.toList_map]
    cases kind <;> decide
  have hkind : isTagName kind.name = true
      ∧ rawTextTags.contains kind.name = true
      ∧ kind.name ≠ "" ∧ '<' ∉ kind.name.toList
      ∧ ∀ c ∈ kind.name.toList, c.isAlpha = true := by
    cases kind <;> decide
  obtain ⟨htag, hraw, hne, hlt, halpha⟩ := hkind
  have hstart : (startTag kind.name (String.join (attrs.map Attr.render))).toList.foldl
      Lexer.step ⟨.data, out⟩
      = ⟨.rawText kind.name, out ++ [.start kind.name (attrs.flatMap Attr.token)]⟩ := by
    have hs := foldl_start (tag := kind.name) attrs (by rwa [hsafe]) out
    rw [hsafe] at hs
    simp only [Lexer.afterStart, hlo, hraw, ↓reduceIte] at hs
    exact hs
  have hren : renderGo false (.raw kind attrs body)
      = startTag kind.name (String.join (attrs.map Attr.render))
        ++ escapeRaw kind.name body ++ endTag kind.name := by
    simp only [renderGo, renderToGo, Bool.false_eq_true, ↓reduceIte, endTagTo_eq, escapeRawTo_eq,
      escapeRaw_eq, startTagTo_eq]
    apply String.ext
    simp [List.append_assoc]
  rw [hren]
  simp only [String.toList_append, List.foldl_append, hstart]
  have hno : NoCloseTag kind.name.toList ([] ++ (escapeRaw kind.name body).toList) := by
    rw [List.nil_append, escapeRaw_eq, String.toList_ofList]
    exact noCloseTag_escapeRawChars hlt body.toList
  have hnc : NoCommentOpen ([] ++ (escapeRaw kind.name body).toList) := by
    rw [List.nil_append, escapeRaw_eq, String.toList_ofList]
    exact noCommentOpen_escapeRawChars kind.name.toList body.toList
  have hm0 : rawPending kind.name (.rawText kind.name) = some [] := by simp [rawPending]
  obtain ⟨m', pend', out', hbody, hm', hout'⟩ := foldl_rawBody hne _ hm0 hno hnc
  rw [hbody]
  have hend : (endTag kind.name).toList = '<' :: '/' :: (kind.name.toList ++ ['>']) := by
    simp [endTag]
  rw [hend, List.foldl_cons, step_lt_of_rawPending hm', List.foldl_cons]
  have h2 : Lexer.step ⟨.rawTextLt kind.name, out' ++ pend'.map .char⟩ '/'
      = ⟨.rawTextEnd kind.name [], out' ++ pend'.map .char⟩ := by
    simp [Lexer.step]
  rw [h2, List.foldl_append, foldl_rawTextEnd halpha]
  simp only [List.nil_append, List.foldl_cons, List.foldl_nil, Lexer.step, String.ofList_toList,
    hlo, beq_self_eq_true, ↓reduceIte, hout']
  simp [tokensGo, List.append_assoc]

mutual

private theorem foldl_renderText : ∀ (page : Html) (out : List Token),
    (renderText page).toList.foldl Lexer.step ⟨.data, out⟩ = ⟨.data, out ++ tokensText page⟩
  | .text s, out => by
    simp only [renderText, renderTextTo, tokensText]
    exact foldl_escape s out
  | .element .., out => by simp [renderText, renderTextTo, tokensText]
  | .raw .., out => by simp [renderText, renderTextTo, tokensText]
  | .fragment children, out => by
    simp only [renderText, renderTextTo, tokensText]
    exact foldl_renderTextAll children out

private theorem foldl_renderTextAll : ∀ (pages : List Html) (out : List Token),
    (renderTextAll pages).toList.foldl Lexer.step ⟨.data, out⟩ = ⟨.data, out ++ tokensTextAll pages⟩
  | [], out => by simp [renderTextAll, renderTextAllTo, tokensTextAll]
  | page :: pages, out => by
    rw [renderTextAll_cons, String.toList_append, List.foldl_append, foldl_renderText page,
      foldl_renderTextAll pages]
    simp [tokensTextAll]

private theorem foldl_renderGo : ∀ (inForeign : Bool) (page : Html) (out : List Token),
    (renderGo inForeign page).toList.foldl Lexer.step ⟨.data, out⟩
      = ⟨.data, out ++ tokensGo inForeign page⟩
  | inForeign, .text s, out => by
    simp only [renderGo, renderToGo, tokensGo]
    exact foldl_escape s out
  | inForeign, .element tag attrs children, out => by
    by_cases ht : isTagName (safeName tag)
    · have start := foldl_start attrs ht
      have finish := foldl_finish ht
      rw [renderGo, renderToGo, tokensGo]
      simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hvoid
        have hnotraw : rawTextTags.contains (safeName tag).toLower = false := by
          have hdisj : ∀ t ∈ voidTags, rawTextTags.contains t = false := by decide
          exact hdisj _ (List.contains_iff_mem.mp hvoid)
        rw [startTagTo_eq, String.empty_append]
        have hs := start out
        simp only [Lexer.afterStart, hnotraw, Bool.false_eq_true, ↓reduceIte] at hs
        exact hs
      split
      · rename_i hraw
        rw [endTagTo_eq, startTagTo_eq, String.empty_append, String.toList_append, List.foldl_append]
        have hs := start out
        simp only [Lexer.afterStart, hraw, ↓reduceIte] at hs
        rw [hs, foldl_finish_raw hraw]
        simp
      split
      · rename_i hnotraw _
        have hnotraw' : rawTextTags.contains (safeName tag).toLower = false := by
          cases hr : rawTextTags.contains (safeName tag).toLower <;> simp_all
        rw [endTagTo_eq, renderTextAllTo_eq, startTagTo_eq, String.empty_append,
          String.toList_append, List.foldl_append, String.toList_append, List.foldl_append]
        have hs := start out
        simp only [Lexer.afterStart, hnotraw', Bool.false_eq_true, ↓reduceIte] at hs
        rw [hs, foldl_renderTextAll children, finish]
        simp
      · rename_i hnotraw _
        have hnotraw' : rawTextTags.contains (safeName tag).toLower = false := by
          cases hr : rawTextTags.contains (safeName tag).toLower <;> simp_all
        rw [endTagTo_eq, renderAllToGo_eq, startTagTo_eq, String.empty_append,
          String.toList_append, List.foldl_append, String.toList_append, List.foldl_append]
        have hs := start out
        simp only [Lexer.afterStart, hnotraw', Bool.false_eq_true, ↓reduceIte] at hs
        rw [hs, foldl_renderAllGo _ children, finish]
        simp
    · simp only [renderGo, renderToGo, tokensGo, ht, Bool.not_false, ↓reduceIte]
      exact foldl_renderAllGo inForeign children out
  | false, .raw kind attrs body, out => foldl_raw_node kind attrs body out
  | true, .raw kind attrs body, out => by simp [renderGo, renderToGo, tokensGo]
  | inForeign, .fragment children, out => by
    simp only [renderGo, renderToGo, tokensGo]
    exact foldl_renderAllGo inForeign children out

private theorem foldl_renderAllGo : ∀ (inForeign : Bool) (pages : List Html) (out : List Token),
    (renderAllGo inForeign pages).toList.foldl Lexer.step ⟨.data, out⟩
      = ⟨.data, out ++ tokensAllGo inForeign pages⟩
  | _, [], out => by simp [renderAllGo, renderAllToGo, tokensAllGo]
  | inForeign, page :: pages, out => by
    rw [renderAllGo_cons, String.toList_append, List.foldl_append, foldl_renderGo inForeign page,
      foldl_renderAllGo inForeign pages]
    simp [tokensAllGo]

end

mutual

theorem tokensGo_sub : ∀ (inForeign : Bool) (page : Html) (t : Token),
    t ∈ tokensGo inForeign page → t ∈ page.tokens
  | _, .text _, _, ht => ht
  | inForeign, .element tag attrs children, t, ht => by
    simp only [tokens, tokensGo] at ht ⊢
    split
    · rename_i hnt; simp only [hnt, ↓reduceIte] at ht
      exact tokensAllGo_sub inForeign children t ht
    · rename_i hnt; simp only [hnt, Bool.false_eq_true, ↓reduceIte] at ht
      split
      · rename_i hv; simp only [hv, ↓reduceIte] at ht; exact ht
      · rename_i hv; simp only [hv, Bool.false_eq_true, ↓reduceIte] at ht
        split
        · rename_i hr; simp only [hr, ↓reduceIte] at ht; exact ht
        · rename_i hr; simp only [hr, Bool.false_eq_true, ↓reduceIte] at ht
          split
          · rename_i hrc; simp only [hrc, ↓reduceIte] at ht; exact ht
          · rename_i hrc; simp only [hrc, Bool.false_eq_true, ↓reduceIte] at ht
            cases hf : foreignTags.contains (safeName tag).toLower
            · simp only [hf, Bool.or_false] at ht ⊢
              simp only [List.cons_append, List.mem_cons, List.mem_append] at ht ⊢
              rcases ht with rfl | ht | ht
              · exact Or.inl rfl
              · exact Or.inr (Or.inl (tokensAllGo_sub inForeign children t ht))
              · exact Or.inr (Or.inr ht)
            · simp only [hf, Bool.or_true] at ht ⊢
              exact ht
  | false, .raw .., _, ht => ht
  | true, .raw .., _, ht => by simp [tokensGo] at ht
  | inForeign, .fragment children, t, ht => tokensAllGo_sub inForeign children t ht

theorem tokensAllGo_sub : ∀ (inForeign : Bool) (pages : List Html) (t : Token),
    t ∈ tokensAllGo inForeign pages → t ∈ tokensAll pages
  | _, [], _, ht => by simp [tokensAllGo] at ht
  | inForeign, page :: pages, t, ht => by
    simp only [tokensAll, tokensAllGo, List.mem_append] at ht ⊢
    rcases ht with ht | ht
    · exact Or.inl (tokensGo_sub inForeign page t ht)
    · exact Or.inr (tokensAllGo_sub inForeign pages t ht)

end

/-- A browser reads every page `render` writes as the tree it was rendered from. -/
theorem lex_render (page : Html) : lex page.render = some page.tokens := by
  simp [lex, render, tokens, foldl_renderGo false page []]

/-- A void element renders as its start tag, whatever children it is given. -/
theorem render_void {tag : String} (h : voidTags.contains (safeName tag).toLower)
    (attrs : List Attr) (children : List Html) :
    render (.element tag attrs children) = startTag (safeName tag) (String.join (attrs.map Attr.render)) := by
  have hvoid : ∀ t ∈ voidTags, isTagName t := by decide
  have ht : isTagName (safeName tag) := by
    rw [← isTagName_toLower]
    exact hvoid _ (List.contains_iff_mem.mp h)
  simp [render, renderGo, renderToGo, ht, List.contains_iff_mem.mp h, startTagTo_eq]

private def schemeChar (c : Char) : Bool :=
  c.isAlphanum || c == '+' || c == '-' || c == '.'

/-- The scheme a browser reads from the characters of a URL, lowercased: what comes before the
first `:`, if it is a letter and then letters, digits, `+`, `-` and `.`, as in the URL
standard's scheme state. Otherwise the URL is relative and has none. -/
@[no_expose] def scheme? (url : List Char) : Option String :=
  match url, url.dropWhile schemeChar with
  | c :: _, ':' :: _ =>
    if c.isAlpha then some (String.ofList ((url.takeWhile schemeChar).map Char.toLower)) else none
  | _, _ => none

private theorem schemeChar_plain {c : Char} (h : schemeChar c) :
    urlBlank c = false ∧ c ≠ ':' ∧ c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [schemeChar, Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower,
      Char.isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ((((h | h) | h) | h) | h) | h
    all_goals first
      | (subst h; decide)
      | (simp only [urlBlank, decide_eq_false_iff_not, ge_iff_le, UInt32.le_iff_toNat_le] at h ⊢
         simp at h ⊢
         omega)
  all_goals (rintro rfl; exact absurd h (by decide))

private theorem scheme?_some {view : List Char} {scheme : String} (h : scheme? view = some scheme) :
    ∃ pre rest, view = pre ++ ':' :: rest ∧ (∀ c ∈ pre, schemeChar c)
      ∧ scheme = String.ofList (pre.map Char.toLower) := by
  unfold scheme? at h
  split at h
  · rename_i c cs rest hdrop
    split at h
    · refine ⟨(c :: cs).takeWhile schemeChar, rest, ?_, fun d hd => List.all_eq_true.mp List.all_takeWhile d hd, ?_⟩
      · rw [← hdrop, List.takeWhile_append_dropWhile]
      · exact (Option.some.inj h).symm
    · simp at h
  · simp at h

private theorem filter_scheme {pre rest : List Char} (h : ∀ c ∈ pre, schemeChar c) :
    (pre ++ ':' :: rest).filter (!urlBlank ·) = pre ++ ':' :: rest.filter (!urlBlank ·) := by
  rw [List.filter_append, List.filter_eq_self.mpr fun c hc => by simp [(schemeChar_plain (h c hc)).1]]
  simp [urlBlank]

private theorem not_protocolRelative_of_scheme {pre rest : List Char}
    (hpre : ∀ c ∈ pre, schemeChar c) : isProtocolRelative (pre ++ ':' :: rest) = false := by
  cases pre with
  | nil =>
    cases rest with
    | nil => rfl
    | cons _ _ => rfl
  | cons c cs =>
    have hc := schemeChar_plain (hpre c (by simp))
    simp only [List.cons_append]
    cases cs ++ ':' :: rest with
    | nil => rfl
    | cons b bs =>
      simp [isProtocolRelative, hc.2.2.1, hc.2.2.2.1]

private theorem safeUrl_of_scheme {url : String} {pre rest : List Char}
    (h : url.toList.filter (!urlBlank ·) = pre ++ ':' :: rest) (hpre : ∀ c ∈ pre, schemeChar c) :
    safeUrl url = if allowedSchemes.contains (String.ofList (pre.map Char.toLower)) then url
      else blockedUrl := by
  have hstop : ∀ c ∈ pre, (c != ':' && c != '/' && c != '?' && c != '#') = true := fun c hc => by
    have := schemeChar_plain (hpre c hc)
    simp [this.2.1, this.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2]
  simp [safeUrl, h, not_protocolRelative_of_scheme hpre, List.takeWhile_append_of_pos hstop]

theorem safeUrl_eq (url : String) : safeUrl url = url ∨ safeUrl url = blockedUrl := by
  unfold safeUrl
  dsimp only
  split
  · exact .inr rfl
  · split
    · split
      · exact .inl rfl
      · exact .inr rfl
    · exact .inl rfl

private theorem pre_blocked {pre rest : List Char} (hpre : ∀ c ∈ pre, schemeChar c)
    (h : blockedUrl.toList.filter (!urlBlank ·) = pre ++ ':' :: rest) : pre = "about".toList := by
  have hstop : ∀ c ∈ pre, (c != ':') = true := fun c hc => by
    simp [(schemeChar_plain (hpre c hc)).2.1]
  have := congrArg (List.takeWhile (· != ':')) h
  rw [List.takeWhile_append_of_pos hstop] at this
  simp only [List.takeWhile_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.append_nil] at this
  rw [← this]
  decide

/-- Whatever scheme a browser reads from the URL `safeUrl` returns, whichever blanks and controls
it ignores, is one of `allowedSchemes`, or `about` when the URL was blocked: never `javascript`,
`data` or `vbscript`, in any case or spacing. -/
theorem safeUrl_scheme (url : String) {view : List Char} {scheme : String}
    (hview : view.filter (!urlBlank ·) = (safeUrl url).toList.filter (!urlBlank ·))
    (hscheme : scheme? view = some scheme) :
    scheme ∈ allowedSchemes ∨ (safeUrl url = blockedUrl ∧ scheme = "about") := by
  obtain ⟨pre, rest, rfl, hpre, rfl⟩ := scheme?_some hscheme
  rw [filter_scheme hpre] at hview
  have about : safeUrl url = blockedUrl → String.ofList (pre.map Char.toLower) = "about" := by
    intro hb
    rw [hb] at hview
    rw [pre_blocked hpre hview.symm]
    decide
  rcases safeUrl_eq url with hu | hb
  · rw [hu] at hview
    rw [safeUrl_of_scheme hview.symm hpre] at hu
    split at hu
    · exact .inl (List.elem_iff.mp (by assumption))
    · exact .inr ⟨hu ▸ rfl, about (hu ▸ rfl)⟩
  · exact .inr ⟨hb, about hb⟩

/-! ## `lex` in linear time

`Lexer.step` appends what it reads to all it has read, so `lex` written with it takes time
quadratic in the page. What a step appends depends only on its mode (`Lexer.step_out`), so
`lexFast` keeps the tokens newest first and reverses them once; `lex_eq_lexFast` makes it what
compiled code runs, and the theorems above stay about `lex`. -/

/-- A step appends to what was read, and what it appends depends only on the mode. -/
theorem Lexer.step_out (l : Lexer) (c : Char) :
    l.step c = ⟨(Lexer.step ⟨l.mode, []⟩ c).mode, l.out ++ (Lexer.step ⟨l.mode, []⟩ c).out⟩ := by
  obtain ⟨m, out⟩ := l
  cases m <;> simp only [Lexer.step] <;> (repeat' split) <;> simp

/-- One step of `lexFast`: the mode, and the tokens read so far, newest first. -/
def Lexer.stepRev (s : Lexer.Mode × List Token) (c : Char) : Lexer.Mode × List Token :=
  let l := Lexer.step ⟨s.1, []⟩ c
  (l.mode, l.out.reverse ++ s.2)

/-- `lex`, with the tokens kept newest first and reversed once. -/
def lexFast (page : String) : Option (List Token) :=
  match page.toList.foldl Lexer.stepRev (.data, []) with
  | (.data, rev) => some rev.reverse
  | _ => none

private theorem foldl_stepRev : ∀ (cs : List Char) (m : Lexer.Mode) (rev : List Token),
    let r := cs.foldl Lexer.stepRev (m, rev)
    let l := cs.foldl Lexer.step ⟨m, rev.reverse⟩
    r.1 = l.mode ∧ r.2.reverse = l.out
  | [], _, _ => by simp
  | c :: cs, m, rev => by
    simp only [List.foldl_cons]
    rw [Lexer.step_out ⟨m, rev.reverse⟩ c]
    have := foldl_stepRev cs (Lexer.step ⟨m, []⟩ c).mode ((Lexer.step ⟨m, []⟩ c).out.reverse ++ rev)
    simpa [Lexer.stepRev, List.reverse_append] using this

@[csimp] theorem lex_eq_lexFast : @lex = @lexFast := by
  funext page
  have h := foldl_stepRev page.toList .data []
  simp only [List.reverse_nil] at h
  unfold lex lexFast
  obtain ⟨h1, h2⟩ := h
  revert h1 h2
  generalize page.toList.foldl Lexer.stepRev (.data, []) = r
  generalize page.toList.foldl Lexer.step ⟨.data, []⟩ = l
  obtain ⟨m, rev⟩ := r
  obtain ⟨m', out⟩ := l
  rintro (rfl : m = m') (rfl : rev.reverse = out)
  cases m <;> rfl

end Lanes.Html
