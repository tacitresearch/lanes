/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Lib.Mail
import Tests.Oracle.Basic

/-!
`Lanes.Mail.Message.bytes` against Python's `email` package (`oracles/aiosmtpd/main.py`): random
messages, with names, subjects and bodies of any text (non-ASCII, blanks at either end, `=?`,
controls, lines far over 998 octets, line breaks of every kind), written by us and read by
Python. What Python reads must be what was written: each mailbox's name and address, the
subject, the bodies, and no defect. A case holds the message and its bytes, so that a recorded
answer stops agreeing when the bytes we write change.
-/

namespace Tests.Oracle.Message

open Lanes Lanes.Mail

def addressTexts : List String :=
  ["a@b.co", "shop@example.com", "first.last+tag@mail.example.org", "x_y-z@sub-1.example.org",
    "o'brien@x.example"]

def textChars : List Char :=
  "aZ09 .,;:<>@\"'()[]\\=?_-!*+/éÅ€😀".toList

def bodyChars : List Char :=
  "ab .=\t\r\n éÅ€😀-<>".toList

def mailboxJson (m : Mailbox) : Json := .arr #[.str m.name, .str m.address.val]

def bodyText : Body → Option String × Option String
  | .text t => (some t, none)
  | .html h => (none, some h)
  | .both t h => (some t, some h)

def specJson (m : Message) : Json :=
  let (text, html) := bodyText m.body
  Json.mkObj [("from", mailboxJson m.from_), ("to", .arr (m.to.map mailboxJson).toArray),
    ("cc", .arr (m.cc.map mailboxJson).toArray), ("subject", .str m.subject),
    ("date", (m.date.toUnix : Json)), ("id", .str m.messageId.val),
    ("text", (text.map Json.str).getD .null), ("html", (html.map Json.str).getD .null),
    ("wire", .str (String.ofList (m.bytes.map fun b => Char.ofNat b.toNat)))]

def address? (j : Json) : Option Address := do Address.of? (← j.getStr?.toOption)

def mailbox? (j : Json) : Option Mailbox := do
  let arr ← j.getArr?.toOption
  match arr.toList with
  | [n, a] => return { name := ← n.getStr?.toOption, address := ← address? a }
  | _ => none

def mailboxes? (j : Json) : Option (List Mailbox) := do
  (← j.getArr?.toOption).toList.mapM mailbox?

def body? (text html : Json) : Option Body :=
  match text.getStr?.toOption, html.getStr?.toOption with
  | some t, some h => some (.both t h)
  | some t, none => some (.text t)
  | none, some h => some (.html h)
  | none, none => none

def spec? (j : Json) : Option (Message × String) := do
  let m : Message := {
    from_ := ← mailbox? (j.getObjValD "from")
    to := ← mailboxes? (j.getObjValD "to")
    cc := ← mailboxes? (j.getObjValD "cc")
    subject := ← (j.getObjValD "subject").getStr?.toOption
    date := Civil.DateTime.ofUnix (← (j.getObjValD "date").getInt?.toOption)
    messageId := ← address? (j.getObjValD "id")
    body := ← body? (j.getObjValD "text") (j.getObjValD "html") }
  return (m, ← (j.getObjValD "wire").getStr?.toOption)

/-- The name a reader shows: none for a blank one, which is not written. -/
def shown (m : Mailbox) : Json :=
  .arr #[.str (if m.name.toList.all (· == ' ') then "" else m.name), .str m.address.val]

/-- A body as a reader gives it: its lines between CR LF, and one after the last when the body
is the message's whole. -/
def read (whole : Bool) (text : String) : String :=
  "\r\n".intercalate ((splitLines [] text.toList).map String.ofList) ++ (if whole then "\r\n" else "")

def expected (m : Message) : Json :=
  let whole := !(m.body matches .both ..)
  let (text, html) := bodyText m.body
  Json.mkObj [("from", .arr #[shown m.from_]), ("to", .arr (m.to.map shown).toArray),
    ("cc", .arr (m.cc.map shown).toArray), ("subject", .str m.subject),
    ("text", ((text.map (read whole)).map Json.str).getD .null),
    ("html", ((html.map (read whole)).map Json.str).getD .null), ("defects", .arr #[])]

def answer (c : Case) : Answer := do
  let j ← (Json.parse (← String.fromUTF8? c.input)).toOption
  let (m, wire) ← spec? j
  unless String.ofList (m.bytes.map fun b => Char.ofNat b.toNat) == wire do none
  return expected m

/-! ## Where Python reads otherwise -/

/-- A name as Python's `display_name` gives it: each run of blanks one space. -/
def collapse (s : String) : String :=
  let words := (s.toList.map fun c => if c == '\t' then ' ' else c).splitOn ' '
  let rec go : List (List Char) → List Char
    | [] => []
    | [w] => w
    | w :: rest => w ++ (if w.isEmpty then [] else [' ']) ++ go rest
  String.ofList (go words)

def collapseNames (j : Json) : Json :=
  match j.getArr?.toOption with
  | some arr => .arr (arr.map fun m => match m.getArr?.toOption.map Array.toList with
    | some [.str n, a] => .arr #[.str (collapse n), a]
    | _ => m)
  | none => j

def normalize (j : Json) (dropDefects : Bool) : Json :=
  match j with
  | .obj fields => .obj (fields.filterMap fun (k, v) =>
      if k == "defects" && dropDefects then none
      else if k == "from" || k == "to" || k == "cc" then some (k, collapseNames v)
      else some (k, v))
  | _ => j

def control (c : Char) : Bool := c.toNat < 32 && c != '\t' || c.toNat == 127

def headerControls (m : Message) : Bool :=
  ((m.from_ :: m.to ++ m.cc).any fun b => b.name.toList.any control) || m.subject.toList.any control

def known (c : Case) (go : Answer) : Option String := do
  let j ← (Json.parse (← String.fromUTF8? c.input)).toOption
  let (m, _) ← spec? j
  let ours ← answer c
  let theirs ← go
  let defects := match theirs.getObjValD "defects" |>.getArr?.toOption with
    | some ds => ds.toList.all (· == .str "NonPrintableDefect")
    | none => false
  if normalize ours false == normalize theirs false then
    some "Python's display_name makes each run of blanks in a name one space; ours writes the name as given"
  else if headerControls m && defects && normalize ours true == normalize theirs true then
    some "Python counts a control character in a header as a defect, encoded or not; ours encodes it"
  else none

def textGen : Gen String := do
  match ← Gen.below 12 with
  | 0 => return ""
  | 1 => return String.ofList (List.replicate (60 + (← Gen.below 1100)) 'x')
  | 2 | 3 => return " " ++ (← Gen.text textChars 20) ++ " "
  | 4 => Gen.text (textChars ++ ['\t', '\x01']) 20
  | _ => Gen.text textChars 30

def bodyGen : Gen String := do
  let lines ← Gen.list (← Gen.below 5) do
    match ← Gen.below 10 with
    | 0 => return String.ofList (List.replicate (← Gen.below 1200) (← Gen.pick "a.= é".toList))
    | 1 | 2 => return "." ++ (← Gen.text bodyChars 10)
    | _ => Gen.text bodyChars 40
  return "\n".intercalate lines

def mailboxGen (all : List Address) (fallback : Address) : Gen Mailbox := do
  let name ← match ← Gen.below 4 with
    | 0 => pure ""
    | 1 => Gen.pick ["Lanes Shop", "Zoë Ångström", "  ", "O'Brien, Pat", "a  b", "=?x?="]
    | _ => textGen
  return { name, address := all.getD (← Gen.below all.length) fallback }

def messageGen (all : List Address) (fallback : Address) : Gen Message := do
  let to ← Gen.list (1 + (← Gen.below 3)) (mailboxGen all fallback)
  let cc ← Gen.list (← Gen.below 2) (mailboxGen all fallback)
  let body ← match ← Gen.below 3 with
    | 0 => Body.text <$> bodyGen
    | 1 => Body.html <$> bodyGen
    | _ => Body.both <$> bodyGen <*> bodyGen
  let from_ ← mailboxGen all fallback
  let subject ← textGen
  let date := Civil.DateTime.ofUnix (1764320700 + (← Gen.below 100000000))
  return { from_, to, cc, subject, date, messageId := fallback, body }

def caseOf (m : Message) : Case := ⟨"read", (Json.compress (specJson m)).toUTF8⟩

def package : Package :=
  match addressTexts.filterMap Address.of? with
  | [] =>
    { name := "message", reference := .python "aiosmtpd", edges := [],
      case := return ⟨"read", .empty⟩, answer }
  | first :: rest =>
    let all := first :: rest
    let simple : Message := {
      from_ := { name := "Lanes Shop", address := first }
      to := [{ address := first }]
      subject := "Hello"
      date := Civil.DateTime.ofUnix 1764320700
      messageId := first
      body := .text "Hello\nworld" }
    { name := "message", reference := .python "aiosmtpd", shrinks := false, recorded := 80,
      edges := [caseOf simple, caseOf { simple with body := .both "a\r\n.b" "<p>é</p>" },
        caseOf { simple with subject := " leading", to := [{ name := "Zoë", address := first }] }]
      case := caseOf <$> messageGen all first
      answer, known }

end Tests.Oracle.Message
