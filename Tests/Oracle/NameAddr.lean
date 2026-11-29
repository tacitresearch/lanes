/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Lib.Mail.Address
import Lanes.Lib.Mail.Message
import Tests.Oracle.Basic

/-!
`Mail.NameAddr.read?` and `readList?` against Go's `net/mail.ParseAddress` and
`ParseAddressList` (`oracles/go/mail`), and against what `Lanes/Lib/Mail/Message.lean` writes.
-/

namespace Tests.Oracle.NameAddr

open Lanes Lanes.Mail

def json (a : NameAddr) : Json := Json.mkObj [("address", a.address), ("name", a.name)]

def answer (c : Case) : Answer := do
  let s ← String.fromUTF8? c.input
  match c.op with
  | "parse" => json <$> NameAddr.read? s
  | "list" => (fun as => Json.arr (as.map json).toArray) <$> NameAddr.readList? s
  | _ => none

/-! ## Cases -/

def names : List String :=
  ["Ann", "Ann Lee", "John Q. Public", "\"Lee, Ann\"", "\"a \\\"b\\\" c\"", "\"back\\\\slash\"",
    "Zoë", "\"Zoë Ω\"", "日本 語", "=?UTF-8?Q?J=C3=B6rg?=", "=?utf-8?q?J=c3=b6rg_M?=",
    "=?UTF-8?B?SsO2cmc=?=", "=?utf-8?b?SsO2cmc=?=", "=?US-ASCII?Q?Keith_Moore?=",
    "=?ISO-8859-1?Q?Andr=E9?=", "=?iso-8859-1?B?QW5kcuk=?=", "=?UTF-8?Q?a?= =?UTF-8?Q?b?=",
    "=?UTF-8?Q?a?= b =?UTF-8?Q?c?=", "=?UTF-8?Q?a?=  \t=?UTF-8?B?Yg==?=", "=?UTF-8?Q?a?=b",
    "x=?UTF-8?Q?a?=", "\"=?UTF-8?Q?a?=\"", "=?KOI8-R?Q?a?=", "=?UTF-8?X?a?=", "=?UTF-8?Q?a=ZZ?=",
    "=?UTF-8?Q?a=4?=", "=?UTF-8?B?SsO2cm?=", "=?UTF-8?B?SsO2cmd=?=", "=?UTF-8?Q?a=0D=0Ab?=",
    "=?UTF-8?Q?=C3?=", "=?US-ASCII?Q?=E9?=", "=?UTF-8?Q??=", "=??Q?a?=", "=?UTF-8?Q?a?b?=",
    "=?UTF-8*en?Q?a?=", "=?UTF-8?Q?a_b=5F=3D=3F?=", "=?UTF-8?Q?=7F?=", "\"\"", "\"a\tb\"",
    "\"a\\\tb\"", "\"é\\é\"", "a\"b\"c", "(note) Ann", "Ann (note)", "Ann:", ".", "a..b", "A@B",
    "\"unclosed", "a\\b", "", "", "", " "]

def locals : List String :=
  ["a", "first.last", "o'brien", "a+tag", "!#$%&'*+/=?^_`{|}~-", "é", "用户", "a..b", ".a", "a.",
    "", "\"q\"", "\"a b\"", "\"a@b\"", "\"\"", "\"a\\\"b\"", "\"é\"", "\"a\tb\"", "a b", "A",
    String.ofList (List.replicate 64 'l'), String.ofList (List.replicate 65 'l'),
    String.ofList (List.replicate 33 'é'), "\"" ++ String.ofList (List.replicate 65 'l') ++ "\""]

def domains : List String :=
  ["b.co", "mail.example.com", "b", "[1.2.3.4]", "[IPv6:::1]", "-b.co", "b_c.co", "é.example",
    "例え.jp", "a..co", ".co", "co.", "B.CO", "xn--bcher-kva.example", "!.#",
    String.ofList (List.replicate 250 'd') ++ ".co", String.ofList (List.replicate 251 'd') ++ ".co"]

def addrSpec : Gen String := do
  let at_ ← Gen.pick ["@", "@", "@", "@", "@", "@", "@", "@", " @", "@ ", " @ ", "@\t", "", "@@"]
  return (← Gen.pick locals) ++ at_ ++ (← Gen.pick domains)

def mailbox : Gen String := do
  let addr ← addrSpec
  let name ← Gen.pick names
  match ← Gen.below 16 with
  | 0 | 1 | 2 => return addr
  | 3 => return " " ++ addr ++ " "
  | 4 => return "<" ++ addr ++ ">"
  | 5 => return name ++ "<" ++ addr ++ ">"
  | 6 => return name ++ " < " ++ addr ++ " > "
  | 7 => return name ++ " <" ++ addr ++ "> (note)"
  | 8 => return addr ++ " (" ++ name ++ ")"
  | 9 => return name ++ " " ++ (← Gen.pick names) ++ " <" ++ addr ++ ">"
  | 10 => return name ++ " " ++ addr
  | 11 => return name ++ " <" ++ addr
  | 12 => return "group: " ++ name ++ " <" ++ addr ++ ">;"
  | _ => return name ++ " <" ++ addr ++ ">"

def alphabet : List Char := "ab.@<>\"() ,;:\\[]é-_+'=?QB\t\r\n".toList

def text : Gen String := do
  match ← Gen.below 12 with
  | 0 => Gen.text alphabet 14
  | 1 | 2 | 3 => Gen.mutate alphabet (← mailbox)
  | _ => mailbox

def case : Gen Case := do
  if ← Gen.chance 70 then return Oracle.text (← text) "parse"
  let n ← Gen.below 4
  let parts ← Gen.list (n + 1) text
  let sep ← Gen.pick [",", ", ", " , ", ",,", ";"]
  let tail ← Gen.pick ["", "", "", ","]
  return Oracle.text (sep.intercalate parts ++ tail) "list"

def edges : List Case :=
  (["a@b.co", "Ann Lee <a@b.co>", "\"Lee, Ann\" <a@b.co>", "=?UTF-8?Q?J=C3=B6rg?= <j@b.co>",
    "Zoë <zoë@例え.jp>", "<a@b.co>", "a@b.co (Ann)", "a @ b.co", "Ann <a@b.co", "", "a@[127.0.0.1]",
    "Mary Smith <mary@x.test>, jdoe@example.org, Who? <one@y.test>"].map (Oracle.text · "parse"))
  ++ ["a@b.co, Ann <c@d.co>", "a@b.co,", ",a@b.co", "a@b.co,,c@d.co", "", "a@b.co; c@d.co",
    "\"a, b\" <c@d.co>, e@f.co"].map (Oracle.text · "list")

/-! ## Where ours departs from Go -/

/-- The text with its quoted strings taken out, and whether one held a tab. -/
def unquoted : List Char → List Char × Bool
  | [] => ([], false)
  | '"' :: rest =>
    match _h : quoted? rest with
    | some (_, after) =>
      let (out, tab) := unquoted after
      (out, tab)
    | none =>
      let body := rest.takeWhile (· != '"')
      ([], body.contains '\t')
  | c :: rest =>
    let (out, tab) := unquoted rest
    (c :: out, tab)
termination_by cs => cs.length
decreasing_by
  · have := quoted?_length (cs := rest) (by assumption); simp only [List.length_cons]; omega
  · simp

def atoms (s : List Char) : List (List Char) :=
  ((unquoted s).1.splitBy fun a b => wordChar a && wordChar b).filter fun w => w.all wordChar

def Departure := List Char → Bool

/-- A quoted string that reads once its tabs are spaces. -/
def tabQuoted (s : List Char) : Bool :=
  let quotes := s.splitBy fun a b => a != '"' && b != '"'
  s.contains '\t' && quotes.any fun q => q.contains '\t' &&
    (lex ('"' :: q.map (fun c => if c == '\t' then ' ' else c) ++ ['"'])).isSome

def undecoded (s : List Char) : Bool :=
  (atoms s).any fun w =>
    match wordParts? w with
    | some (charset, encoding, text) => (decodeWord? charset encoding text).isNone
    | none => false

def overBounds (s : List Char) (go : Json) : Bool :=
  let addresses := match go with
    | .arr as => as.toList
    | a => [a]
  s.length > mailbox_max_chars || addresses.any fun a =>
    match a.getObjVal? "address" with
    | .ok (.str a) =>
      match (a.splitOn "@").reverse with
      | d :: l => d.utf8ByteSize > domain_max_bytes ||
          ("@".intercalate l.reverse).utf8ByteSize > local_max_bytes
      | [] => false
    | _ => false

def emptyEntry (s : List Char) : Bool :=
  match lex s with
  | some ts => (splitCommas ts).any (·.isEmpty)
  | none => false

/-- A blank before `@` or before `>`, outside a quoted string. -/
def blankInside (s : List Char) : Bool :=
  let out := (unquoted s).1
  (out.zip out.tail).any fun (a, b) => isBlank a && (b == '@' || b == '>')

def package : Package where
  name := "nameaddr"
  reference := .go "mail"
  answers := "nameaddr.jsonl"
  edges := edges
  case := case
  answer := answer
  known c go :=
    match String.fromUTF8? c.input, answer c, go with
    | some s, none, some go =>
      let cs := s.toList
      let out := (unquoted cs).1
      if out.any (fun c => c == '(' || c == ')') then
        some "Go reads comments, and a name from the one after an address; ours refuses them"
      else if out.any (fun c => c == ':' || c == ';') then some "Go reads a group; ours refuses it"
      else if out.contains '[' then some "Go reads a domain literal; ours a dot-atom"
      else if tabQuoted cs then some "Go keeps a tab of a quoted string; ours refuses a control character"
      else if undecoded cs then
        some "Go reads an encoded word that does not decode as an atom, an invalid byte as U+FFFD, and keeps a control character one decodes to; ours refuses each"
      else if overBounds cs go then
        some "ours bounds a local part at 64 bytes, a domain at 253 and a mailbox at 1024 characters"
      else if c.op == "list" && emptyEntry cs then
        some "Go skips an empty entry of a list (obs-addr-list); ours refuses it"
      else none
    | some s, some _, none =>
      if blankInside s.toList then
        some "ours takes blanks before `@` and `>` (RFC 5322's CFWS); Go refuses them"
      else none
    | _, _, _ => none

end Tests.Oracle.NameAddr
