/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Mail.Basic
public import Lanes.Lib.Encoding.Base64
public import Lanes.Lib.Net.Percent
public import Lanes.Lib.Unicode.GeneralCategory
public import Lanes.Lib.Unicode.Marks
public import Lanes.Lib.Mail.SeparatorForms

/-!
# Addresses of mail, read with their names

`NameAddr.read?` reads one `mailbox` of RFC 5322 §3.4 and `NameAddr.readList?` a list of them
between commas, from the text of an unfolded header field. `Grammar` states what is accepted,
and `Lanes/Lib/Mail/AddressSound.lean` proves the readers accept exactly that.

Accepted:

- `addr-spec` alone, or `[phrase] "<" addr-spec ">"`, with spaces and tabs between tokens;
- a local part that is a dot-atom or a quoted string, and a domain that is a dot-atom;
- a phrase of atoms, which may hold dots, quoted strings and encoded words of RFC 2047 (`B` or
  `Q`; UTF-8, US-ASCII or ISO-8859-1), encoded words next to each other joined without a space;
- a character past ASCII that is not `hidden` in an atom or a quoted string (RFC 6532), and in
  a name U+200C and U+200D among them;
- an atom that holds an encoded word and more (`=?utf-8?q?a?=b`), as its own text: RFC 2047 §5
  makes it no encoded word, and Go's `net/mail` reads it so.

Refused:

- comments, groups, domain literals, routes and a line break;
- a control character of ASCII or a `hidden` character, written or encoded;
- a `disguise` in a local part or a domain: a `blankForm`, such as U+200D and U+3164, a space
  past ASCII, and a `separatorForm`, such as U+FF20, which NFKD makes `@`, and U+3002, which
  UTS 46 makes `.`;
- an atom shaped as an encoded word that does not decode;
- an empty list entry;
- a local part over `local_max_bytes`, a domain over `domain_max_bytes`, and a text over
  `mailbox_max_chars` (`list_max_chars` for a list).
-/

@[expose] public section

namespace Lanes.Mail

/-- A mailbox as read: the name shown, empty for none, and the two sides of the address, a
quoted local part without its quotes. -/
structure NameAddr where
  name : String
  localPart : String
  domain : String
  deriving DecidableEq, Repr, Hashable

inductive Token where
  /-- A longest run of `wordChar`. -/
  | atom (cs : List Char)
  /-- A quoted string's content, each quoted pair as its character. -/
  | quoted (cs : List Char)
  | lt
  | gt
  | at
  | comma
  deriving DecidableEq, Repr

def mailbox_max_chars : Nat := 1024

def list_max_chars : Nat := 65536

/-- RFC 5321 §4.5.3.1.1. -/
def local_max_bytes : Nat := 64

def domain_max_bytes : Nat := 253

def isBlank (c : Char) : Bool := c == ' ' || c == '\t'

/-- U+200C and U+200D, which Persian and Indic words and emoji of several parts are spelled with. -/
def joiner (c : Char) : Bool := c == '\u200c' || c == '\u200d'

/-- A character past ASCII that hides or reorders text: of general category Cc (U+0080 to
U+009F), Cf but a `joiner`, Zl (U+2028) or Zp (U+2029). -/
def hidden (c : Char) : Bool :=
  128 ≤ c.toNat && !joiner c && [.Cc, .Cf, .Zl, .Zp].contains (Unicode.generalCategory c)

/-- A character past ASCII whose compatibility decomposition holds a separator of an address: a
character of ASCII that is no `wordChar`, a dot, or U+3002. -/
def separatorForm (c : Char) : Bool :=
  separatorFormRanges.any fun (first, last) => first ≤ c.toNat && c.toNat ≤ last

/-- A space past ASCII: of general category Zs. -/
def wideSpace (c : Char) : Bool := 128 ≤ c.toNat && Unicode.generalCategory c == .Zs

/-- A character shown as nothing: Default_Ignorable_Code_Point, each `joiner` among them, or
U+2800, a Braille pattern of no dots. -/
def blankForm (c : Char) : Bool :=
  128 ≤ c.toNat && (Unicode.defaultIgnorable c || c == '\u2800')

/-- A character with which an address is shown as another address. -/
def disguise (c : Char) : Bool := blankForm c || wideSpace c || separatorForm c

/-- A character that prints, or one past ASCII that is not `hidden`. -/
def printing (c : Char) : Bool := visible c || (128 ≤ c.toNat && !hidden c)

/-- RFC 5322's `specials` but the dot. -/
def delimiters : List Char := ['(', ')', '<', '>', '[', ']', ':', ';', '@', '\\', ',', '"']

/-- `atext` of RFC 6532, or a dot. -/
def wordChar (c : Char) : Bool := printing c && !delimiters.contains c

def qtext (c : Char) : Bool := (printing c && c != '"' && c != '\\') || c == ' '

/-- What may follow a backslash in a quoted string. -/
def quotable (c : Char) : Bool := printing c || c == ' '

/-- Neither a control character of ASCII, so no line break, nor `hidden`. -/
def clean (c : Char) : Bool := 32 ≤ c.toNat && c.toNat != 127 && !hidden c

def doubledDot : List Char → Bool
  | '.' :: '.' :: _ => true
  | _ :: rest => doubledDot rest
  | [] => false

/-- `dot-atom-text`, for a run of `wordChar`: atoms between single dots. -/
def dotAtom (cs : List Char) : Bool :=
  !cs.isEmpty && cs.head? != some '.' && cs.getLast? != some '.' && !doubledDot cs

/-! ## Encoded words -/

/-- The bytes `Q` text stands for (RFC 2047 §4.2). -/
def qBytes? : List Char → Option (List UInt8)
  | [] => some []
  | '=' :: a :: b :: rest => do
    let x ← Http.hexValue? a
    let y ← Http.hexValue? b
    (UInt8.ofNat (16 * x + y) :: ·) <$> qBytes? rest
  | '_' :: rest => (32 :: ·) <$> qBytes? rest
  | c :: rest => if visible c && c != '=' then (UInt8.ofNat c.toNat :: ·) <$> qBytes? rest else none

def payload? (encoding : Char) (text : List Char) : Option (List UInt8) :=
  if encoding = 'B' ∨ encoding = 'b' then Base64.decodeList .std text
  else if encoding = 'Q' ∨ encoding = 'q' then qBytes? text
  else none

/-- The text bytes are in a character set, named in any case. -/
def charsetText? (charset : List Char) (bytes : List UInt8) : Option (List Char) :=
  let name := String.ofList (charset.map Char.toLower)
  if name = "utf-8" then (String.fromUTF8? ⟨bytes.toArray⟩).map (·.toList)
  else if name = "us-ascii" then
    if bytes.all (· < 128) then some (bytes.map fun b => Char.ofNat b.toNat) else none
  else if name = "iso-8859-1" then some (bytes.map fun b => Char.ofNat b.toNat)
  else none

/-- What an encoded word of these three parts stands for, if it is `clean` text. -/
def decodeWord? (charset : List Char) (encoding : Char) (text : List Char) : Option (List Char) := do
  let bytes ← payload? encoding text
  let chars ← charsetText? charset bytes
  if chars.all clean then some chars else none

/-- The parts of `=?charset?encoding?text?=`, for an atom of that shape. -/
def wordParts? : List Char → Option (List Char × Char × List Char)
  | '=' :: '?' :: rest =>
    match rest.dropWhile (· != '?') with
    | '?' :: encoding :: '?' :: rest' =>
      if rest'.dropWhile (· != '?') = ['?', '='] ∧ rest.takeWhile (· != '?') ≠ [] ∧ encoding ≠ '?' then
        some (rest.takeWhile (· != '?'), encoding, rest'.takeWhile (· != '?'))
      else none
    | _ => none
  | _ => none

/-! ## Tokens -/

/-- The content of a quoted string after its opening quote, and what follows its closing one. -/
def quoted? : List Char → Option (List Char × List Char)
  | [] => none
  | '"' :: rest => some ([], rest)
  | '\\' :: c :: rest =>
    if quotable c then (quoted? rest).map fun (ds, rest) => (c :: ds, rest) else none
  | c :: rest => if qtext c then (quoted? rest).map fun (ds, rest) => (c :: ds, rest) else none

theorem quoted?_length {cs ds rest : List Char} (h : quoted? cs = some (ds, rest)) :
    rest.length < cs.length := by
  fun_induction quoted? cs generalizing ds with
  | case1 => cases h
  | case2 => cases h; simp
  | case3 c rest hq ih =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨ds', rest', h, -, rfl⟩ := h
    have := ih h
    simp only [List.length_cons]; omega
  | case4 => simp_all
  | case5 c rest _ _ hq ih =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨ds', rest', h, -, rfl⟩ := h
    have := ih h
    simp only [List.length_cons]; omega
  | case6 => simp_all

def delimiter? (c : Char) : Option Token :=
  if c = '<' then some .lt else if c = '>' then some .gt else if c = '@' then some .at
  else if c = ',' then some .comma else none

def lex (cs : List Char) : Option (List Token) :=
  match cs with
  | [] => some []
  | c :: rest =>
    if isBlank c then lex rest
    else if c = '"' then
      match _h : quoted? rest with
      | some (ds, rest') => (Token.quoted ds :: ·) <$> lex rest'
      | none => none
    else if wordChar c then
      (Token.atom (c :: rest.takeWhile wordChar) :: ·) <$> lex (rest.dropWhile wordChar)
    else
      match delimiter? c with
      | some t => (t :: ·) <$> lex rest
      | none => none
termination_by cs.length
decreasing_by
  · simp
  · have := quoted?_length (cs := rest) (ds := ds) (rest := rest') (by assumption); simp only [List.length_cons]; omega
  · have := (List.dropWhile_suffix wordChar (l := rest)).length_le; simp only [List.length_cons]; omega
  · simp

/-! ## A mailbox of tokens -/

def Token.isWord : Token → Bool
  | .atom _ | .quoted _ => true
  | _ => false

/-- A word of a phrase: whether it was an encoded word, and its text. -/
def word? : Token → Option (Bool × List Char)
  | .atom cs =>
    match wordParts? cs with
    | some (charset, encoding, text) => (decodeWord? charset encoding text).map (true, ·)
    | none => some (false, cs)
  | .quoted cs => some (false, cs)
  | _ => none

/-- Words with a space between them, but none between two encoded words (RFC 2047 §6.2). -/
def joinWords : List (Bool × List Char) → List Char
  | [] => []
  | [(_, w)] => w
  | (e, w) :: (e', w') :: rest =>
    if e && e' then w ++ joinWords ((e', w') :: rest) else w ++ ' ' :: joinWords ((e', w') :: rest)

def localPart? : Token → Option (List Char)
  | .atom cs => if dotAtom cs then some cs else none
  | .quoted cs => if cs.isEmpty then none else some cs
  | _ => none

def utf8Size (cs : List Char) : Nat := (String.ofList cs).utf8ByteSize

def addrSpec? (l d : Token) : Option (String × String) :=
  match localPart? l, d with
  | some cs, .atom ds =>
    if dotAtom ds ∧ utf8Size cs ≤ local_max_bytes ∧ utf8Size ds ≤ domain_max_bytes ∧
        (cs ++ ds).all (!disguise ·) then
      some (String.ofList cs, String.ofList ds)
    else none
  | _, _ => none

def mailbox? (ts : List Token) : Option NameAddr :=
  match ts.takeWhile Token.isWord, ts.dropWhile Token.isWord with
  | [l], [.at, d] => (addrSpec? l d).map fun (l, d) => ⟨"", l, d⟩
  | ws, [.lt, l, .at, d, .gt] => do
    let words ← ws.mapM word?
    let (l, d) ← addrSpec? l d
    some ⟨String.ofList (joinWords words), l, d⟩
  | _, _ => none

def splitCommas : List Token → List (List Token)
  | [] => [[]]
  | .comma :: ts => [] :: splitCommas ts
  | t :: ts =>
    match splitCommas ts with
    | g :: gs => (t :: g) :: gs
    | [] => [[t]]

/-! ## The grammar -/

namespace Grammar

/-- The inside of a quoted string and its content: `qtext`, or a backslash and a `quotable`. -/
inductive Quoted : List Char → List Char → Prop
  | nil : Quoted [] []
  | plain {c : Char} {cs ds : List Char} :
      qtext c = true → Quoted cs ds → Quoted (c :: cs) (c :: ds)
  | pair {c : Char} {cs ds : List Char} :
      quotable c = true → Quoted cs ds → Quoted ('\\' :: c :: cs) (c :: ds)

/-- A text and its tokens: blanks between them, and no atom followed by a `wordChar`. -/
inductive Tokens : List Char → List Token → Prop
  | nil : Tokens [] []
  | blank {c : Char} {cs : List Char} {ts : List Token} :
      isBlank c = true → Tokens cs ts → Tokens (c :: cs) ts
  | delimiter {c : Char} {t : Token} {cs : List Char} {ts : List Token} :
      delimiter? c = some t → Tokens cs ts → Tokens (c :: cs) (t :: ts)
  | quoted {body ds cs : List Char} {ts : List Token} :
      Quoted body ds → Tokens cs ts → Tokens ('"' :: body ++ '"' :: cs) (.quoted ds :: ts)
  | atom {as cs : List Char} {ts : List Token} :
      as ≠ [] → (∀ c ∈ as, wordChar c = true) → (∀ c, cs.head? = some c → wordChar c = false) →
      Tokens cs ts → Tokens (as ++ cs) (.atom as :: ts)

/-- `=?charset?encoding?text?=` (RFC 2047 §2). -/
def Shaped (cs charset : List Char) (encoding : Char) (text : List Char) : Prop :=
  cs = '=' :: '?' :: charset ++ '?' :: encoding :: '?' :: text ++ ['?', '='] ∧
    '?' ∉ charset ∧ charset ≠ [] ∧ encoding ≠ '?' ∧ '?' ∉ text

/-- A word of a phrase and its text: an atom of the shape of an encoded word is one. -/
inductive Word : Token → Bool × List Char → Prop
  | atom {cs : List Char} : (∀ charset encoding text, ¬Shaped cs charset encoding text) →
      Word (.atom cs) (false, cs)
  | encoded {cs charset text ds : List Char} {encoding : Char} :
      Shaped cs charset encoding text → decodeWord? charset encoding text = some ds →
      Word (.atom cs) (true, ds)
  | quoted {cs : List Char} : Word (.quoted cs) (false, cs)

inductive Words : List Token → List (Bool × List Char) → Prop
  | nil : Words [] []
  | cons {t : Token} {w : Bool × List Char} {ts : List Token} {ws : List (Bool × List Char)} :
      Word t w → Words ts ws → Words (t :: ts) (w :: ws)

/-- `local-part = dot-atom / quoted-string`, not empty. -/
inductive LocalPart : Token → List Char → Prop
  | dotAtom {cs : List Char} : dotAtom cs = true → LocalPart (.atom cs) cs
  | quoted {cs : List Char} : cs ≠ [] → LocalPart (.quoted cs) cs

/-- `addr-spec = local-part "@" dot-atom`, within the two bounds and with no `disguise`. -/
inductive AddrSpec : List Token → List Char → List Char → Prop
  | mk {l : Token} {cs ds : List Char} : LocalPart l cs → Mail.dotAtom ds = true →
      utf8Size cs ≤ local_max_bytes → utf8Size ds ≤ domain_max_bytes →
      (∀ c ∈ cs ++ ds, disguise c = false) → AddrSpec [l, .at, .atom ds] cs ds

/-- `mailbox = addr-spec / [phrase] "<" addr-spec ">"`. -/
inductive Mailbox : List Token → NameAddr → Prop
  | addrSpec {ts : List Token} {l d : List Char} : AddrSpec ts l d →
      Mailbox ts ⟨"", String.ofList l, String.ofList d⟩
  | nameAddr {ws ts : List Token} {words : List (Bool × List Char)} {l d : List Char} :
      Words ws words → AddrSpec ts l d →
      Mailbox (ws ++ .lt :: ts ++ [.gt])
        ⟨String.ofList (joinWords words), String.ofList l, String.ofList d⟩

inductive Mailboxes : List (List Token) → List NameAddr → Prop
  | nil : Mailboxes [] []
  | cons {ts : List Token} {a : NameAddr} {groups : List (List Token)} {as : List NameAddr} :
      Mailbox ts a → Mailboxes groups as → Mailboxes (ts :: groups) (a :: as)

def Text (cs : List Char) (a : NameAddr) : Prop :=
  cs.length ≤ mailbox_max_chars ∧ ∃ ts, Tokens cs ts ∧ Mailbox ts a

/-- `mailbox-list = mailbox *("," mailbox)`. -/
def ListText (cs : List Char) (as : List NameAddr) : Prop :=
  cs.length ≤ list_max_chars ∧ ∃ groups, groups ≠ [] ∧
    Tokens cs ([Token.comma].intercalate groups) ∧ Mailboxes groups as

end Grammar

/-! ## The readers -/

namespace NameAddr

def read? (s : String) : Option NameAddr :=
  if s.length ≤ mailbox_max_chars then (lex s.toList).bind mailbox? else none

def readList? (s : String) : Option (List NameAddr) :=
  if s.length ≤ list_max_chars then (lex s.toList).bind fun ts => (splitCommas ts).mapM mailbox?
  else none

/-- The inside of a quoted string for this content: a backslash before each `"` and `\`. -/
def quote : List Char → List Char
  | [] => []
  | c :: cs => if c = '"' ∨ c = '\\' then '\\' :: c :: quote cs else c :: quote cs

def localText (cs : List Char) : List Char :=
  if dotAtom cs && cs.all wordChar then cs else '"' :: quote cs ++ ['"']

/-- The `addr-spec`, `local@domain` with the local part quoted when it is no dot-atom, when it is
read as this local part and domain. -/
def address? (a : NameAddr) : Option String :=
  let text := String.ofList (localText a.localPart.toList ++ '@' :: a.domain.toList)
  if read? text = some ⟨"", a.localPart, a.domain⟩ then some text else none

/-- The strict mailbox, when the address is one `Address.valid` takes. -/
def mailbox? (a : NameAddr) : Option Mailbox := a.address?.bind (Mailbox.of? · a.name)

end NameAddr

end Lanes.Mail
