/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Lib.Mail.Address
import Lanes.Lib.Mail.Message
import Tests.Oracle.Basic
import Tests.Aws.Mail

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

/-! ## What the message writer writes, and what the strict check takes -/

def shown : List String :=
  ["", " ", "Ann", "Ann Lee", "Lee, Ann", "Jörg Müller", "日本語", "a  b", " a", "a ", "=?x", "a.b",
    "\"quoted\"", "a\\b", "<x@y.co>", "x@y.co", "a (b)", "_?=!*+-/", "😀 smile",
    String.ofList (List.replicate 70 'n'), String.ofList (List.replicate 40 'é'),
    "long " ++ String.ofList (List.replicate 30 '😀')]

def strict : List String :=
  ["a@b.co", "first.last+tag@mail.example.com", "!#$%&'*+/=?^_`{|}~-@xn--bcher-kva.example",
    String.ofList (List.replicate 64 'l') ++ "@sub-1.example.org"]

/-- A header field's value unfolded: its lines, each after the first begun with a space. -/
def unfolded (lines : List (List Char)) : String := String.ofList ([' '].intercalate lines)

def readsBack (m : Mailbox) : Bool :=
  let name := if m.name.toList.all (· == ' ') then "" else m.name
  match NameAddr.read? (unfolded (Mail.mailbox [] m)) with
  | some a => a.name == name && a.address == m.address.val && a.mailbox? == some { m with name }
  | none => false

def written : List Mailbox :=
  shown.flatMap fun name => strict.filterMap fun address => Mailbox.of? address name

/-- The addresses the strict check took of the cases its own oracle generates. -/
def strictCases : List String :=
  ((Checks.Mail.package.cases 5000 0).toList.filterMap fun c => String.fromUTF8? c.input).filter
    fun s => (Address.of? s).isSome

def run (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)

def tests : List (String × Bool) :=
  [ ("nameaddr: a name, an encoded name, a quoted local part and UTF-8",
      NameAddr.read? "Ann Lee <a@b.co>" == some ⟨"Ann Lee", "a", "b.co"⟩
        && NameAddr.read? "=?UTF-8?Q?J=C3=B6rg?= =?utf-8?b?IE0=?= <j@b.co>" == some ⟨"Jörg M", "j", "b.co"⟩
        && NameAddr.read? "\"Lee, Ann\" <\"a b\"@b.co>" == some ⟨"Lee, Ann", "a b", "b.co"⟩
        && NameAddr.read? "Zoë <zoë@例え.jp>" == some ⟨"Zoë", "zoë", "例え.jp"⟩
        && NameAddr.read? " a@b.co " == some ⟨"", "a", "b.co"⟩),
    ("nameaddr: a line break, an encoded one, a comment, a group and a literal are refused",
      ["a@b.co\r\nBcc: x@y.co", "=?UTF-8?Q?a=0D=0ABcc:_x?= <a@b.co>", "a@b.co (Ann)",
        "g: a@b.co;", "a@[1.2.3.4]", "=?KOI8-R?Q?a?= <a@b.co>", "=?UTF-8?B?!?= <a@b.co>",
        "Ann <a@b.co", "Ann a@b.co", "", "<>", "\"\"@b.co", "=?US-ASCII?Q?=E9?= <a@b.co>",
        "=?UTF-8?Q?=7F?= <a@b.co>", "a@b.co;", "a..b@c.co"].all fun s => (NameAddr.read? s).isNone),
    ("nameaddr: each charset is read, and only encoded words next to each other join",
      NameAddr.read? "=?ISO-8859-1?Q?Andr=E9?= <a@b.co>" == some ⟨"André", "a", "b.co"⟩
        && NameAddr.read? "=?us-ascii?q?Keith_Moore?= <a@b.co>" == some ⟨"Keith Moore", "a", "b.co"⟩
        && NameAddr.read? "=?UTF-8?Q?a?= b =?UTF-8?Q?c?= =?UTF-8?Q?d?= <a@b.co>" == some ⟨"a b cd", "a", "b.co"⟩),
    ("nameaddr: each bound is taken at the limit and refused one past it",
      (NameAddr.read? (run 1015 'n' ++ " <a@b.co>")).isSome
        && (NameAddr.read? (run 1016 'n' ++ " <a@b.co>")).isNone
        && (NameAddr.read? (run 64 'l' ++ "@b.co")).isSome && (NameAddr.read? (run 65 'l' ++ "@b.co")).isNone
        && (NameAddr.read? ("a@" ++ run 250 'd' ++ ".co")).isSome
        && (NameAddr.read? ("a@" ++ run 251 'd' ++ ".co")).isNone
        && (NameAddr.readList? (run 65530 ' ' ++ "a@b.co")).isSome
        && (NameAddr.readList? (run 65531 ' ' ++ "a@b.co")).isNone),
    ("nameaddr: a list, and no empty entry",
      NameAddr.readList? "\"a, b\" <c@d.co>, e@f.co" == some [⟨"a, b", "c", "d.co"⟩, ⟨"", "e", "f.co"⟩]
        && (NameAddr.readList? "a@b.co,").isNone && (NameAddr.readList? "").isNone),
    ("nameaddr: the strict mailbox of an address that is one, none of another",
      ((NameAddr.read? "Ann <a@b.co>").bind (·.mailbox?)) == Mailbox.of? "a@b.co" "Ann"
        && ((NameAddr.read? "Zoë <zoë@b.co>").bind (·.mailbox?)).isNone),
    (s!"nameaddr: {written.length} mailboxes the message writer writes read back", 80 ≤ written.length
      && written.all readsBack),
    (s!"nameaddr: {strictCases.length} addresses the strict check takes are read as themselves",
      300 ≤ strictCases.length && strictCases.all fun s =>
        (NameAddr.read? s).map (fun a => (a.name, a.address)) == some ("", s)) ]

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

/-- The text with its quoted strings taken out, all after one that does not close. -/
def unquoted : List Char → List Char
  | [] => []
  | '"' :: rest =>
    match _h : quoted? rest with
    | some (_, after) => unquoted after
    | none => []
  | c :: rest => c :: unquoted rest
termination_by cs => cs.length
decreasing_by
  · have := quoted?_length (cs := rest) (by assumption); simp only [List.length_cons]; omega
  · simp

def atoms (s : List Char) : List (List Char) :=
  ((unquoted s).splitBy fun a b => wordChar a && wordChar b).filter fun w => w.all wordChar

def Departure := List Char → Bool

/-- The text with each tab inside a quoted string made a space. -/
def spaceTabs : Bool → List Char → List Char
  | _, [] => []
  | true, '\\' :: c :: rest => '\\' :: (if c == '\t' then ' ' else c) :: spaceTabs true rest
  | true, '"' :: rest => '"' :: spaceTabs false rest
  | true, c :: rest => (if c == '\t' then ' ' else c) :: spaceTabs true rest
  | false, '"' :: rest => '"' :: spaceTabs true rest
  | false, c :: rest => c :: spaceTabs false rest

/-- Why an atom shaped as an encoded word is refused, when Go reads it. -/
def undecoded (s : List Char) : Option String :=
  (atoms s).findSome? fun w =>
    match wordParts? w with
    | some (charset, encoding, text) =>
      match payload? encoding text with
      | none => some "Go reads an atom shaped as an encoded word whose text is not Q or strict Base64 as itself, or as Base64 with unused bits set; ours refuses it"
      | some bytes =>
        match charsetText? charset bytes with
        | none =>
          if ["utf-8", "us-ascii", "iso-8859-1"].contains (String.ofList (charset.map Char.toLower)) then
            some "Go reads a byte of an encoded word that is not its charset's as U+FFFD; ours refuses it"
          else some "Go drops an encoded word of a charset it does not know when a word came before it; ours refuses it"
        | some chars =>
          if chars.all clean then none
          else some "Go keeps a control character an encoded word decodes to; ours refuses it"
    | none => none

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
  let out := unquoted s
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
      let cs := spaceTabs false s.toList
      let out := unquoted cs
      if out.any (fun c => c == '(' || c == ')') then
        some "Go reads comments, and a name from the one after an address; ours refuses them"
      else if out.any (fun c => c == ':' || c == ';') then some "Go reads a group; ours refuses it"
      else if out.contains '[' then some "Go reads a domain literal; ours a dot-atom"
      else if cs != s.toList && (answer ⟨c.op, (String.ofList cs).toUTF8⟩).isSome then
        some "Go keeps a tab of a quoted string; ours refuses a control character"
      else if let some reason := undecoded cs then some reason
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
