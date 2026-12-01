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
`ParseAddressList` (`oracles/go/mail`), and against what `Lanes/Lib/Mail/Message.lean` writes;
`Mail.separatorFormRanges` against the NFKD of Python's `unicodedata` (`oracles/unicode`).
-/

namespace Tests.Oracle.NameAddr

open Lanes Lanes.Mail

/-- Go's `Address` is the local part without its quotes, `@` and the domain. -/
def json (a : NameAddr) : Json :=
  Json.mkObj [("address", a.localPart ++ "@" ++ a.domain), ("name", a.name)]

def answer (c : Case) : Answer := do
  let s ← String.fromUTF8? c.input
  match c.op with
  | "parse" => json <$> NameAddr.read? s
  | "list" => (fun as => Json.arr (as.map json).toArray) <$> NameAddr.readList? s
  | _ => none

/-! ## What the message writer writes, and what the strict check takes -/

def shown : List String :=
  ["", " ", "Ann", "Ann Lee", "Lee, Ann", "Jörg Müller", "日本語", "a  b", " a", "a ", "=?x", "a.b",
    "\"quoted\"", "a\\b", "<x@y.co>", "x@y.co", "a (b)", "_?=!*+-/", "😀 smile", "=?utf-8?q?a?=b",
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
  | some a => a.name == name && a.address? == some m.address.val && a.mailbox? == some { m with name }
  | none => false

def written : List Mailbox :=
  shown.flatMap fun name => strict.filterMap fun address => Mailbox.of? address name

/-- The addresses the strict check took of the cases its own oracle generates. -/
def strictCases : List String :=
  ((Checks.Mail.package.cases 5000 0).toList.filterMap fun c => String.fromUTF8? c.input).filter
    fun s => (Address.of? s).isSome

def run (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)

def u (codePoint : Nat) : String := String.singleton (Char.ofNat codePoint)

def nameOf (s : String) : Option String := (NameAddr.read? s).map (·.name)

def addressOf (s : String) : Option String := (NameAddr.read? s).bind (·.address?)

def addressReadsBack (s : String) : Bool :=
  match NameAddr.read? s with
  | some a => a.address?.bind NameAddr.read? == some ⟨"", a.localPart, a.domain⟩
  | none => false

/-- U+0080, U+0085 and U+009F (Cc), U+2028 (Zl), U+2029 (Zp), and of Cf: a soft hyphen, the
zero-width space, the marks and overrides of direction, the isolates, a byte order mark and a tag. -/
def hiddenPoints : List Nat :=
  [0x80, 0x85, 0x9F, 0x2028, 0x2029, 0xAD, 0x200B, 0x200E, 0x200F, 0x202A, 0x202E, 0x2066, 0x2069,
    0x2060, 0xFEFF, 0xE0001, 0xE007F]

def ordinaryNames : List String :=
  ["Jörg Müller", "Zoë Ω", "日本語", "한국어", "Ann\u00a0Lee", "عل\u200cی", "क\u094d\u200dष",
    "👨\u200d👩\u200d👧", "❤\ufe0f", "Ann ＠ Corp"]

def tests : List (String × Bool) :=
  [ ("nameaddr: a name, an encoded name, a quoted local part and UTF-8",
      NameAddr.read? "Ann Lee <a@b.co>" == some ⟨"Ann Lee", "a", "b.co"⟩
        && NameAddr.read? "=?UTF-8?Q?J=C3=B6rg?= =?utf-8?b?IE0=?= <j@b.co>" == some ⟨"Jörg M", "j", "b.co"⟩
        && NameAddr.read? "\"Lee, Ann\" <\"a b\"@b.co>" == some ⟨"Lee, Ann", "a b", "b.co"⟩
        && NameAddr.read? "Zoë <zoë@例え.jp>" == some ⟨"Zoë", "zoë", "例え.jp"⟩
        && NameAddr.read? " a@b.co " == some ⟨"", "a", "b.co"⟩),
    ("nameaddr: US-ASCII is seven bits",
      charsetText? "US-ASCII".toList [65, 127] == some ['A', '\x7f'] && charsetText? "us-ascii".toList [65, 128] == none),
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
    ("nameaddr: the address of a quoted local part is quoted again, and of a dot-atom is bare",
      addressOf "\"a@evil.co\"@good.co" == some "\"a@evil.co\"@good.co"
        && addressOf "\"a b\"@c.co" == some "\"a b\"@c.co"
        && addressOf "\"a\\\"b\\\\c\"@d.co" == some "\"a\\\"b\\\\c\"@d.co"
        && addressOf "\"a..b\"@c.co" == some "\"a..b\"@c.co"
        && addressOf "Ann <\"a\"@b.co>" == some "a@b.co"
        && addressOf "zoë@例え.jp" == some "zoë@例え.jp"
        && (⟨"", "", "b.co"⟩ : NameAddr).address?.isNone
        && (⟨"", "a", "b.co>\r\nBcc: e@x.co"⟩ : NameAddr).address?.isNone
        && (⟨"", "a\nb", "c.co"⟩ : NameAddr).address?.isNone
        && (⟨"x", "a b", "c.co"⟩ : NameAddr).address? == some "\"a b\"@c.co"
        && (NameAddr.read? "\"\"@b.co").isNone),
    ("nameaddr: an address reads back as its local part and domain, and a quoted one is no strict mailbox",
      ["\"a@evil.co\"@good.co", "\"a b\"@c.co", "\"\\\"\"@c.co", "\"\\\\\"@c.co", "\" \"@c.co",
        "\"@\"@c.co", "\"a\\\"b\\\\ @c\"@d.co", "\".a\"@c.co", "\"a.\"@c.co", "\"é ü\"@c.co",
        "\"" ++ run 128 '\\' ++ "\"@" ++ run 250 'd' ++ ".co"].all fun s =>
          addressReadsBack s && ((NameAddr.read? s).bind (·.mailbox?)).isNone),
    ("nameaddr: a control, format or separator character past ASCII is refused, written or encoded",
      hiddenPoints.all fun p =>
        ["Ann" ++ u p ++ " <a@b.co>", "\"a" ++ u p ++ "b\" <a@b.co>", "\"\\" ++ u p ++ "\" <a@b.co>",
          "a" ++ u p ++ "@b.co", "\"a" ++ u p ++ "\"@b.co", "a@b" ++ u p ++ ".co"].all fun s =>
            (NameAddr.read? s).isNone),
    ("nameaddr: a hidden character in an encoded word of each charset and encoding is refused",
      ["=?UTF-8?Q?a=E2=80=AEb?= <a@b.co>", "=?UTF-8?Q?=C2=85?= <a@b.co>", "=?ISO-8859-1?Q?a=85?= <a@b.co>",
        "=?ISO-8859-1?Q?=9F?= <a@b.co>", "=?UTF-8?B?4oCu?= <a@b.co>", "=?UTF-8?Q?=E2=80=A8?= <a@b.co>",
        "=?UTF-8?Q?=E2=80=8B?= <a@b.co>", "=?ISO-8859-1?B?rQ==?= <a@b.co>"].all fun s =>
          (NameAddr.read? s).isNone),
    ("nameaddr: the characters beside the refused ones are read, U+200C and U+200D among them",
      [0xA0, 0xA1, 0xAE, 0x200A, 0x200C, 0x200D, 0x2010, 0x2027, 0x202F, 0xFE0F].all fun p =>
        nameOf ("Ann" ++ u p ++ " <a@b.co>") == some ("Ann" ++ u p)
          && nameOf ("\"a" ++ u p ++ "\" <a@b.co>") == some ("a" ++ u p)),
    ("nameaddr: names of accented Latin, CJK, Persian, Devanagari and emoji are read, written or encoded",
      (ordinaryNames.all fun name =>
        nameOf (name ++ " <a@b.co>") == some name && nameOf ("\"" ++ name ++ "\" <a@b.co>") == some name)
        && nameOf "=?UTF-8?B?8J+RqOKAjfCfkanigI3wn5Gn?= <a@b.co>" == some "👨\u200d👩\u200d👧"
        && nameOf "=?UTF-8?Q?=D8=B9=D9=84=E2=80=8C=DB=8C?= <a@b.co>" == some "عل\u200cی"
        && nameOf "=?ISO-8859-1?Q?J=F6rg=A0M?= <a@b.co>" == some "Jörg\u00a0M"
        && (NameAddr.read? "علی@例え.jp").isSome),
    ("nameaddr: U+FE6B and U+FF20 are refused in a local part and a domain, and read in a name",
      ["a＠b@c.co", "\"a＠b\"@c.co", "a@b＠c.co", "a﹫b@c.co", "a@b﹫c.co", "Ann <a＠evil.co@good.co>"].all
          (fun s => (NameAddr.read? s).isNone)
        && nameOf "a＠b.co <c@d.co>" == some "a＠b.co" && nameOf "\"a﹫b\" <c@d.co>" == some "a﹫b"),
    ("nameaddr: a form of a separator is refused in a local part and a domain, and read in a name",
      (["․", "﹒", "⒈", "…", "㏇", "＜", "＂", "，", "（", "；", "＼", "≮", "¨", "\u1680"].all fun form =>
        ["a" ++ form ++ "b@c.co", "\"a" ++ form ++ "b\"@c.co", "a@c" ++ form ++ "co"].all
            (fun s => (NameAddr.read? s).isNone)
          && nameOf ("a" ++ form ++ "b <a@b.co>") == some ("a" ++ form ++ "b"))
        && ["‣", "‧", "＝", "！", "ａ", "≠", "·"].all fun beside =>
          (NameAddr.read? ("a" ++ beside ++ "b@c" ++ beside ++ "d.co")).isSome),
    ("nameaddr: a joiner, a space past ASCII and a dot of IDNA are refused in a local part and a domain",
      ["ad\u200dmin@good.co", "a@go\u200cod.co", "\"ad\u200cmin\"@good.co", "عل\u200cی@例え.jp",
        "a\u00a0@b.co", "\"a\u3000\"@b.co", "a@b.co\u3000", "a@b\u2000.co", "a\u202f@b.co", "a@c。co",
        "a@c．co", "a@c｡co", "a。b@c.co"].all (fun s => (NameAddr.read? s).isNone)
        && ["a\u200db", "a\u00a0b", "a\u3000", "山田。", "a．b"].all fun name =>
          nameOf (name ++ " <a@b.co>") == some name),
    ("nameaddr: a default-ignorable character and U+2800 are refused in a local part and a domain, \
        and read in a name",
      [0x34F, 0x115F, 0x1160, 0x17B4, 0x180B, 0x2065, 0x2800, 0x3164, 0xFE00, 0xFE0F, 0xFFA0,
          0xFFF0, 0xE0080, 0xE0100, 0xE0FFF].all (fun code =>
        let c := String.singleton (Char.ofNat code)
        ["ad" ++ c ++ "min@good.co", "admin" ++ c ++ "@good.co", "\"ad" ++ c ++ "min\"@good.co",
            "a@go" ++ c ++ "od.co"].all (fun s => (NameAddr.read? s).isNone)
          && nameOf ("a" ++ c ++ "b <a@b.co>") == some ("a" ++ c ++ "b"))
        && [0x34E, 0x350, 0x115E, 0x1161, 0x2801, 0x27FF, 0x3163, 0x3165, 0xFE20, 0xFF9F, 0xFFA1].all
          fun code =>
            let c := String.singleton (Char.ofNat code)
            (NameAddr.read? ("ad" ++ c ++ "min@good.co")).isSome),
    ("nameaddr: an atom that holds an encoded word and more is its own text",
      nameOf "=?utf-8?q?a?=b <a@b.co>" == some "=?utf-8?q?a?=b"
        && nameOf "x=?UTF-8?Q?a?= <a@b.co>" == some "x=?UTF-8?Q?a?="
        && nameOf "=?UTF-8?Q?a?==?UTF-8?Q?b?= <a@b.co>" == some "=?UTF-8?Q?a?==?UTF-8?Q?b?="
        && nameOf "=?UTF-8?Q?=E2=80=AE?=x <a@b.co>" == some "=?UTF-8?Q?=E2=80=AE?=x"
        && nameOf "=?UTF-8?Q?=ZZ?=x <a@b.co>" == some "=?UTF-8?Q?=ZZ?=x"
        && (NameAddr.read? "=?UTF-8?Q?=ZZ?= <a@b.co>").isNone),
    (s!"nameaddr: {written.length} mailboxes the message writer writes read back", 80 ≤ written.length
      && written.all readsBack),
    (s!"nameaddr: {strictCases.length} addresses the strict check takes are read as themselves",
      300 ≤ strictCases.length && strictCases.all fun s =>
        (NameAddr.read? s).map (fun a => (a.name, a.address?)) == some ("", some s)) ]

/-! ## Time at the bounds -/

def padded (n : Nat) (s : String) : String := s ++ run (n - s.length) ' '

/-- Texts of `n` characters, each read: most words, most encoded words, the longest quoted
string of characters past ASCII, and most mailboxes. -/
def atBound (n : Nat) : List String :=
  [padded n (" ".intercalate (List.replicate ((n - 9) / 2) "a") ++ " <a@b.co>"),
    padded n (String.join (List.replicate ((n - 8) / 19) "=?UTF-8?Q?=C3=A9?= ") ++ "<a@b.co>"),
    "\"" ++ run (n - 11) 'é' ++ "\" <a@b.co>",
    padded n (", ".intercalate (List.replicate (n / 8) "a@b.co"))]

/-- Whether `work` held at each of three runs, and the fastest in microseconds: a busy machine
slows a run, and never speeds one. -/
def elapsedMicros (work : Unit → Bool) : IO (Bool × Nat) := do
  let mut right := true
  let mut best := none
  for _ in [0:3] do
    let start ← IO.monoNanosNow
    right := right && work ()
    let took := ((← IO.monoNanosNow) - start) / 1000
    best := some (min took (best.getD took))
  return (right, best.getD 0)

set_option compiler.extract_closed false in
-- Run from `main`: a module's initialisation has a smaller stack than `main` and the tasks.
def timeTests : IO (List (String × Bool)) := do
  let (built, index_us) ← elapsedMicros fun _ =>
    (Unicode.buildGeneralCategories ()).get .Cn 0x202E == .Cf
  let one := atBound mailbox_max_chars
  let (oneRead, one_us) ← elapsedMicros fun _ =>
    (one.take 3).all (NameAddr.read? · |>.isSome) && one.all (NameAddr.readList? · |>.isSome)
  let onePast := atBound (mailbox_max_chars + 1)
  let (oneRefused, onePast_us) ← elapsedMicros fun _ => onePast.all (NameAddr.read? · |>.isNone)
  let list := run list_max_chars ',' :: atBound list_max_chars
  let (listRead, list_us) ← elapsedMicros fun _ =>
    (NameAddr.readList? (run list_max_chars ',')).isNone
      && (list.drop 1).all (NameAddr.readList? · |>.isSome)
  let listPast := (run (list_max_chars + 1) ',' :: atBound (list_max_chars + 1))
  let (listRefused, listPast_us) ← elapsedMicros fun _ => listPast.all (NameAddr.readList? · |>.isNone)
  return [
    (s!"nameaddr: the index of general categories is built in under 500 ms ({index_us} µs)",
      built && index_us < 500000),
    (s!"nameaddr: seven texts of {mailbox_max_chars} characters are read in under 100 ms ({one_us} µs)",
      one.all (·.length == mailbox_max_chars) && oneRead && one_us < 100000),
    (s!"nameaddr: four mailboxes of {mailbox_max_chars + 1} characters are refused in under 10 ms ({onePast_us} µs)",
      oneRefused && onePast_us < 10000),
    (s!"nameaddr: five lists of {list_max_chars} characters are read in under 2000 ms ({list_us} µs)",
      list.all (·.length == list_max_chars) && listRead && list_us < 2000000),
    (s!"nameaddr: five lists of {list_max_chars + 1} characters are refused in under 100 ms ({listPast_us} µs)",
      listRefused && listPast_us < 100000)]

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
    "\"unclosed", "a\\b", "", "", "", " ", "Ann\u0085", "\"a\u2028b\"", "a\u202eb", "\u200bAnn",
    "\"\\\u2066\"", "👨\u200d👩\u200d👧", "عل\u200cی", "a＠b", "=?UTF-8?Q?a=E2=80=AEb?=",
    "=?ISO-8859-1?Q?a=85?=", "=?UTF-8?B?8J+RqOKAjfCfkanigI3wn5Gn?=", "=?UTF-8?Q?=E2=80=AE?=x"]

def locals : List String :=
  ["a", "first.last", "o'brien", "a+tag", "!#$%&'*+/=?^_`{|}~-", "é", "用户", "a..b", ".a", "a.",
    "", "\"q\"", "\"a b\"", "\"a@b\"", "\"\"", "\"a\\\"b\"", "\"é\"", "\"a\tb\"", "a b", "A",
    String.ofList (List.replicate 64 'l'), String.ofList (List.replicate 65 'l'),
    String.ofList (List.replicate 33 'é'), "\"" ++ String.ofList (List.replicate 65 'l') ++ "\"",
    "a＠b", "\"a＠b\"", "a﹫b", "a\u200db", "a\u202eb", "\"a\u0085\"", "ad\u200cmin", "a\u00a0",
    "\"a\u3000b\"", "a。b", "a․b", "\"a＜b\"", "a⒈", "ad\u3164min", "a\ufe0f", "\"a\u2800\"", "a\u034f",
    String.ofList (List.replicate 64 '\u00ad')]

def domains : List String :=
  ["b.co", "mail.example.com", "b", "[1.2.3.4]", "[IPv6:::1]", "-b.co", "b_c.co", "é.example",
    "例え.jp", "a..co", ".co", "co.", "B.CO", "xn--bcher-kva.example", "!.#", "b＠c.co", "b\u200b.co", "go\u200cod.co", "c。co", "b.co\u3000", "c․co", "c﹒co", "c\u3164.co", "㏇.co",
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

def alphabet : List Char := "ab.@<>\"() ,;:\\[]é-_+'=?QB\t\r\n\u0085\u200d\u202e＠。\u00a0\u3164".toList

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
          else some "Go keeps a control character of ASCII or a hidden one (Cc, Cf, Zl, Zp) an encoded word decodes to; ours refuses it"
    | none => none

/-- The addresses Go answered. -/
def addresses (go : Json) : List String :=
  let answers := match go with
    | .arr as => as.toList
    | a => [a]
  answers.filterMap fun a =>
    match a.getObjVal? "address" with
    | .ok (.str a) => some a
    | _ => none

def overBounds (s : List Char) (go : Json) : Bool :=
  s.length > mailbox_max_chars || (addresses go).any fun a =>
    match (a.splitOn "@").reverse with
    | d :: l => d.utf8ByteSize > domain_max_bytes ||
        ("@".intercalate l.reverse).utf8ByteSize > local_max_bytes
    | [] => false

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
      let spaced := spaceTabs false s.toList
      let cs := spaced.map fun c => if hidden c then 'x' else c
      let plain := cs.map fun c => if disguise c then 'x' else c
      let out := unquoted cs
      if out.any (fun c => c == '(' || c == ')') then
        some "Go reads comments, and a name from the one after an address; ours refuses them"
      else if out.any (fun c => c == ':' || c == ';') then some "Go reads a group; ours refuses it"
      else if out.contains '[' then some "Go reads a domain literal; ours a dot-atom"
      else if spaced != s.toList && (answer ⟨c.op, (String.ofList spaced).toUTF8⟩).isSome then
        some "Go keeps a tab of a quoted string; ours refuses a control character"
      else if cs != spaced && (answer ⟨c.op, (String.ofList cs).toUTF8⟩).isSome then
        some "Go reads a control, format or separator character past ASCII (Cc, Cf but U+200C and U+200D, Zl, Zp); ours refuses it"
      else if let some reason := undecoded cs then some reason
      else if (addresses go).any (·.toList.any disguise) && (answer ⟨c.op, (String.ofList plain).toUTF8⟩).isSome then
        some "Go reads a default-ignorable character (U+200D, U+3164), U+2800, a space past ASCII, or a character whose NFKD holds a separator of an address (U+FF20, U+2024), or U+3002, in a local part or a domain; ours refuses it"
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

def goRead (address : String) : Answer := some (Json.mkObj [("address", address), ("name", "")])

def knownTests : List (String × Bool) :=
  [ ("nameaddr: a disguise is a known difference only when ours reads the text without it",
      (package.known (Oracle.text "a＠b@c.co" "parse") (goRead "a＠b@c.co")).isSome
        && (package.known (Oracle.text "ad\u200dmin@c.co" "parse") (goRead "ad\u200dmin@c.co")).isSome
        && (package.known (Oracle.text "a＠b@c..co" "parse") (goRead "a＠b@c..co")).isNone
        && (package.known (Oracle.text "a\u200db@c@d.co" "parse") (goRead "a\u200db@c@d.co")).isNone) ]

/-! ## The forms of a separator -/

namespace Forms

def codePoints : Nat := 0x110000

def blockSize : Nat := 0x1000

/-- A case is `start count` in decimal. -/
def answer (c : Case) : Answer :=
  match c.op, (String.fromUTF8? c.input).map (·.splitOn " " |>.map String.toNat?) with
  | "separators", some [some start, some count] =>
    if start + count ≤ codePoints then
      let forms := ((List.range count).map (start + ·)).filter fun n =>
        if n < 128 then !wordChar (Char.ofNat n) || n == '.'.toNat
        else separatorFormRanges.any fun (first, last) => first ≤ n && n ≤ last
      some (.str (" ".intercalate (forms.map toString)))
    else none
  | _, _ => none

def range (start count : Nat) : Case := Oracle.text s!"{start} {count}" "separators"

def case : Gen Case := do
  let start ← Gen.below codePoints
  return range start (min (← Gen.below 256) (codePoints - start))

/-- Every code point, a block to a case. -/
def package : Package where
  name := "separators"
  reference := .python "unicode"
  edges := ((List.range (codePoints / blockSize)).map fun i => range (blockSize * i) blockSize)
    ++ [range 0 0, range 0 128, range 0x2024 1, range 0x10FFFF 1, range codePoints 0,
      Oracle.text "0 1114113" "separators", Oracle.text "A" "separators"]
  case := case
  answer := answer
  shrinks := false
  recorded := 400
  answers := "separators.jsonl"

end Forms

end Tests.Oracle.NameAddr
