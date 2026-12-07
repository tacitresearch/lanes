/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std
public import Lanes.Lib.Encoding.Digits

/-!
The part of XML 1.0 that S3's answers use, read into a tree: elements, whose attributes are
skipped, text with the five named entities and character references, its line ends read as line
feeds and its characters only those XML allows (§2.2, §2.11), the declaration, comments and
processing instructions, which are skipped. A document type, `CDATA`, a reference to any
other entity, an element nested deeper than `maxDepth`, an end tag that does not match, and
anything after the root are refused, so nothing in a document is expanded or fetched. Every
function is total; the size of what it reads is the HTTP client's limit.
-/

@[expose] public section

namespace Lanes.S3.Xml

inductive Node where
  | element (name : String) (children : List Node)
  | text (s : String)
  deriving Repr, Inhabited

inductive Token where
  | start (name : String)
  | stop (name : String)
  | text (s : String)
  deriving DecidableEq, Repr

def nameChar (c : Char) : Bool := c.isAlphanum || c == '-' || c == '_' || c == '.' || c == ':'

/-- What a name may start with: not a digit, `-` or `.`. -/
private def nameStart (c : Char) : Bool := c.isAlpha || c == '_' || c == ':'

private def isName (name : List Char) : Bool := name.head?.any nameStart

/-- XML 1.0's `Char`: what a document may hold, raw or as a reference. -/
private def xmlChar (n : Nat) : Bool :=
  n == 0x9 || n == 0xA || n == 0xD || (0x20 ≤ n && n ≤ 0xD7FF) || (0xE000 ≤ n && n ≤ 0xFFFD)
    || (0x10000 ≤ n && n ≤ 0x10FFFF)

def space (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- The rest after the first `stop`, if there is one. -/
def after (stop : List Char) : List Char → Option (List Char)
  | [] => none
  | c :: rest => if stop.isPrefixOf (c :: rest) then some ((c :: rest).drop stop.length)
    else after stop rest

/-- The attributes of a start tag, skipped: whether the tag closes itself, and the rest after it. -/
private def skipAttributes (quote : Option Char) : List Char → Option (Bool × List Char)
  | [] => none
  | c :: rest =>
    if !xmlChar c.toNat then none
    else match quote with
    | some q =>
      if c == '<' then none
      else if c == q then skipAttributes none rest
      else skipAttributes (some q) rest
    | none =>
      if c == '"' || c == '\'' then skipAttributes (some c) rest
      else if c == '>' then some (false, rest)
      else if c == '/' then match rest with
        | '>' :: rest => some (true, rest)
        | _ => none
      else if c == '<' || c == '&' then none
      else skipAttributes none rest

/-- The code point a character reference names, decimal or after `x` in hex digits of either
case, with any number of leading zeros and at most the digits of the largest. -/
def codePoint? : List Char → Option Nat
  | 'x' :: hex =>
    let significant := hex.dropWhile (· == '0')
    if hex.isEmpty || significant.length > 6 then none else Digits.ofChars? 16 significant
  | digits =>
    let significant := digits.dropWhile (· == '0')
    if digits.isEmpty || significant.length > 7 then none else Digits.ofChars? 10 digits

private def charRef? (digits : List Char) : Option Char :=
  (codePoint? digits).bind fun n => if xmlChar n then some (Char.ofNat n) else none

@[no_expose] def entity? (name : List Char) : Option Char :=
  match name with
  | ['l', 't'] => some '<'
  | ['g', 't'] => some '>'
  | ['a', 'm', 'p'] => some '&'
  | ['q', 'u', 'o', 't'] => some '"'
  | ['a', 'p', 'o', 's'] => some '\''
  | '#' :: digits => charRef? digits
  | _ => none

/-- Text with its references replaced and a carriage return, alone or before a line feed, read
as a line feed, after `acc` reversed; `none` for a reference that is not one, a `<`, `]]>`, or a
character XML does not allow. Every call is a tail call, so a text of any length takes no stack.
A reference's name runs to the next `;`: those characters are consumed when it is one, and the
text is refused when it is not, so each character is looked at a bounded number of times and the
time is linear in the text. -/
private def unescape : (fuel : Nat) → List Char → List Char → Option (List Char)
  | 0, _, _ => none
  | _, [], acc => some acc.reverse
  | fuel + 1, '&' :: rest, acc =>
    let (name, tail) := rest.span (· != ';')
    match tail, entity? name with
    | ';' :: tail, some c => unescape fuel tail (c :: acc)
    | _, _ => none
  | _, '<' :: _, _ => none
  | _, ']' :: ']' :: '>' :: _, _ => none
  | fuel + 1, '\r' :: '\n' :: rest, acc => unescape fuel rest ('\n' :: acc)
  | fuel + 1, '\r' :: rest, acc => unescape fuel rest ('\n' :: acc)
  | fuel + 1, c :: rest, acc => if xmlChar c.toNat then unescape fuel rest (c :: acc) else none

/-- `s` as XML text: `&`, `<`, `>`, `"` and `'` as entities. -/
def escape (s : String) : String :=
  String.join (s.toList.map fun
    | '&' => "&amp;" | '<' => "&lt;" | '>' => "&gt;" | '"' => "&quot;" | '\'' => "&apos;"
    | c => c.toString)

/-- Scan to `?>`, checking every character is an XML `Char`, returning the rest after `?>`. -/
private def skipPi : List Char → Option (List Char)
  | '?' :: '>' :: tail => some tail
  | c :: rest => if xmlChar c.toNat then skipPi rest else none
  | [] => none

/-- Scan to `-->`, refusing `--` inside a comment, a trailing `-`, and non-XML characters (§2.5). -/
private def skipComment : List Char → Option (List Char)
  | '-' :: '-' :: '>' :: tail => some tail
  | '-' :: '-' :: _ => none
  | c :: rest => if xmlChar c.toNat then skipComment rest else none
  | [] => none

/-- The tokens of a document; `fuel` bounds the steps, one per token or skipped part. -/
@[no_expose] def tokens : (fuel : Nat) → List Char → List Token → Option (List Token)
  | 0, _, _ => none
  | _, [], acc => some acc.reverse
  | fuel + 1, '<' :: '?' :: rest, acc => do
    unless rest.head?.any nameStart do none
    let tail ← skipPi rest
    tokens fuel tail acc
  | fuel + 1, '<' :: '!' :: '-' :: '-' :: rest, acc => do
    let tail ← skipComment rest
    tokens fuel tail acc
  | _, '<' :: '!' :: _, _ => none
  | fuel + 1, '<' :: '/' :: rest, acc =>
    let (name, tail) := rest.span nameChar
    match tail.dropWhile space with
    | '>' :: tail => if isName name then tokens fuel tail (.stop (String.ofList name) :: acc) else none
    | _ => none
  | fuel + 1, '<' :: rest, acc => do
    let (name, tail) := rest.span nameChar
    unless isName name && tail.head?.any (fun c => space c || c == '>' || c == '/') do none
    let (closed, tail) ← skipAttributes none tail
    let name := String.ofList name
    tokens fuel tail ((if closed then [.stop name, .start name] else [.start name]) ++ acc)
  | fuel + 1, chars, acc => do
    let (text, tail) := chars.span (· != '<')
    let text ← unescape (text.length + 1) text []
    tokens fuel tail (.text (String.ofList text) :: acc)

/-- The elements open, innermost first, each with its children so far in reverse. -/
abbrev Stack := List (String × List Node)

private def push (maxDepth : Nat) (stack : Stack) : Token → Option Stack
  | .start name => if stack.length < maxDepth then some ((name, []) :: stack) else none
  | .text s => match stack with
    | (name, children) :: rest => some ((name, .text s :: children) :: rest)
    | [] => if s.all space then some [] else none
  | .stop name => match stack with
    | (open_, children) :: (parent, siblings) :: rest =>
      if open_ == name then some ((parent, .element name children.reverse :: siblings) :: rest)
      else none
    | _ => none

/-- The root element of a document, if it is one this reader understands. -/
@[no_expose] def parse (input : String) (maxDepth : Nat := 16) : Option Node := do
  let chars := input.toList
  let ts ← tokens (chars.length + 1) chars []
  -- The root's parent is a sentinel with no name; text around the root is blanks only.
  let stack ← ts.foldlM (push (maxDepth + 1)) [("", [])]
  match stack with
  | [("", children)] =>
    match children.filter (fun | .text s => !s.all space | _ => true) with
    | [root@(.element _ _)] => some root
    | _ => none
  | _ => none

namespace Node

def name : Node → String
  | .element name _ => name
  | .text _ => ""

def children : Node → List Node
  | .element _ cs => cs
  | .text _ => []

/-- The text directly inside an element. -/
def content (n : Node) : String :=
  String.join (n.children.filterMap fun | .text s => some s | _ => none)

def all (n : Node) (name : String) : List Node := n.children.filter (·.name == name)

def child? (n : Node) (name : String) : Option Node := (n.all name).head?

def text? (n : Node) (name : String) : Option String := (n.child? name).map content

end Node

end Lanes.S3.Xml
