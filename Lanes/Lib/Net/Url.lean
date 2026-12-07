/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Net.Ip
public import Lanes.Lib.Net.Percent

/-!
URI references as RFC 3986 writes them: a scheme, an authority (userinfo, host, port), a path, a
query and a fragment, each kept as written, percent-encoded. A host is an IP address
(`Lanes.Ip`) or a registered name. `parse` reads the grammar of §3 and §4.1, `print` writes a
value back (`parse_print`), `resolve` is §5.2.2 with `removeDots` the algorithm of §5.2.4, and
`normalize` is §6.2.2 (`normalize_normalize`).

Where RFC 3986 and the WHATWG URL Standard disagree we are RFC 3986, with two exceptions that
browsers make: an IP literal is IPv6 (no IPvFuture), and it has no zone (RFC 6874), as in
`Lanes.Ip`. The scheme is case-insensitive (§3.1) and kept in lowercase.
-/

@[expose] public section

namespace Lanes

namespace Url

def isAlpha (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def isHex (c : Char) : Bool := isDigit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

def isUnreserved (c : Char) : Bool := isAlpha c || isDigit c || c == '-' || c == '.' || c == '_' || c == '~'

def isSubDelim (c : Char) : Bool :=
  c == '!' || c == '$' || c == '&' || c == '\'' || c == '(' || c == ')' || c == '*' || c == '+'
    || c == ',' || c == ';' || c == '='

private def isPchar (c : Char) : Bool := isUnreserved c || isSubDelim c || c == ':' || c == '@'

@[no_expose] def isPathChar (c : Char) : Bool := isPchar c || c == '/'

/-- What a query and a fragment may hold besides percent-encodings. -/
@[no_expose] def isQueryChar (c : Char) : Bool := isPchar c || c == '/' || c == '?'

def isUserChar (c : Char) : Bool := isUnreserved c || isSubDelim c || c == ':'

def isNameChar (c : Char) : Bool := isUnreserved c || isSubDelim c

def isSchemeChar (c : Char) : Bool := isAlpha c || isDigit c || c == '+' || c == '-' || c == '.'

/-- Characters that `allowed` admits, and percent-encodings `%HH`. -/
def encoded (allowed : Char → Bool) : List Char → Bool
  | '%' :: h :: l :: rest => if isHex h && isHex l then encoded allowed rest else false
  | '%' :: _ => false
  | c :: rest => if allowed c then encoded allowed rest else false
  | [] => true

def lowerChar (c : Char) : Char := if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def lower (cs : List Char) : List Char := cs.map lowerChar

/-- A scheme as `Url` keeps it: a letter, then letters, digits, `+`, `-` and `.`, in lowercase. -/
def schemeOk : List Char → Bool
  | c :: rest => isAlpha c && (c :: rest).all isSchemeChar && lower (c :: rest) == c :: rest
  | [] => false

end Url

inductive Url.Host where
  | ip (a : Ip.Addr)
  /-- A registered name as written, percent-encoded; not an IPv4 address. -/
  | name (text : String)
  deriving DecidableEq, Repr

structure Url.Authority where
  userinfo : Option String := none
  host : Url.Host
  /-- Digits, possibly none (`http://a:/`). -/
  port : Option String := none
  deriving DecidableEq, Repr

/-- A URI reference (RFC 3986 §4.1): absolute when it has a scheme. -/
structure Url where
  scheme : Option String := none
  authority : Option Url.Authority := none
  path : String := ""
  query : Option String := none
  fragment : Option String := none
  deriving DecidableEq, Repr

namespace Url

/-! ### Printing and parsing -/

def Host.chars : Host → List Char
  | .ip (.v4 n) => Ip.print4 n.val
  | .ip (.v6 n) => '[' :: Ip.print6 n.val ++ [']']
  | .name s => s.toList

def Authority.chars (a : Authority) : List Char :=
  (a.userinfo.map (·.toList ++ ['@'])).getD [] ++ a.host.chars
    ++ (a.port.map (':' :: ·.toList)).getD []

/-- The path as written: after no authority, one that starts with `//` (which resolution can
produce) is written `/.//`, as the WHATWG standard writes it, so that it is not read as one. -/
def pathChars (u : Url) : List Char :=
  if u.authority.isNone && u.path.toList.take 2 == ['/', '/'] then '/' :: '.' :: u.path.toList
  else u.path.toList

def chars (u : Url) : List Char :=
  (u.scheme.map (·.toList ++ [':'])).getD [] ++ (u.authority.map ('/' :: '/' :: ·.chars)).getD []
    ++ u.pathChars ++ (u.query.map ('?' :: ·.toList)).getD []
    ++ (u.fragment.map ('#' :: ·.toList)).getD []

def print (u : Url) : String := String.ofList u.chars

/-- Tail-recursive accumulator helper for `cut`. -/
private def cutGo (c : Char) (acc : List Char) : List Char → List Char × Option (List Char)
  | [] => (acc.reverse, none)
  | x :: xs => if x = c then (acc.reverse, some xs) else cutGo c (x :: acc) xs

/-- What comes before the first `c`, and what follows it if `c` occurs. -/
@[no_expose] def cut (c : Char) (xs : List Char) : List Char × Option (List Char) := cutGo c [] xs

private theorem cutGo_acc (c : Char) (acc xs : List Char) :
    cutGo c acc xs = (acc.reverse ++ (cutGo c [] xs).1, (cutGo c [] xs).2) := by
  induction xs generalizing acc with
  | nil => simp [cutGo]
  | cons x xs ih =>
    simp only [cutGo]
    split
    · simp
    · rw [ih (x :: acc), ih [x]]
      simp [List.append_assoc]

@[simp] theorem cut_nil (c : Char) : cut c [] = ([], none) := by rfl

theorem cut_cons (c x : Char) (xs : List Char) :
    cut c (x :: xs) = if x = c then ([], some xs) else (x :: (cut c xs).1, (cut c xs).2) := by
  simp only [cut, cutGo]
  split
  · rfl
  · rw [cutGo_acc]; simp

/-- Tail-recursive accumulator helper for `breakSlash`. -/
private def breakSlashGo (acc : List Char) : List Char → List Char × List Char
  | [] => (acc.reverse, [])
  | '/' :: rest => (acc.reverse, '/' :: rest)
  | c :: rest => breakSlashGo (c :: acc) rest

/-- The text before the first `/`, and the rest from it. -/
@[no_expose] def breakSlash (xs : List Char) : List Char × List Char := breakSlashGo [] xs

private theorem breakSlashGo_acc (acc xs : List Char) :
    breakSlashGo acc xs = (acc.reverse ++ (breakSlashGo [] xs).1, (breakSlashGo [] xs).2) := by
  induction xs generalizing acc with
  | nil => simp [breakSlashGo]
  | cons c rest ih =>
    by_cases hc : c = '/'
    · subst hc; simp [breakSlashGo]
    · simp only [breakSlashGo.eq_3 _ c rest hc]
      rw [ih (c :: acc), ih [c]]
      simp [List.append_assoc]

@[simp] theorem breakSlash_nil : breakSlash [] = ([], []) := by rfl

@[simp] theorem breakSlash_slash (rest : List Char) : breakSlash ('/' :: rest) = ([], '/' :: rest) := by rfl

theorem breakSlash_cons_ne {c : Char} (hc : c ≠ '/') (rest : List Char) :
    breakSlash (c :: rest) = (c :: (breakSlash rest).1, (breakSlash rest).2) := by
  simp only [breakSlash, breakSlashGo.eq_3 _ c rest hc]
  rw [breakSlashGo_acc]; simp

/-- Tail-recursive accumulator helper for `schemeEnd`. -/
private def schemeEndGo (acc : List Char) : List Char → Option (List Char × List Char)
  | [] => none
  | ':' :: rest => some (acc.reverse, rest)
  | '/' :: _ => none
  | c :: rest => schemeEndGo (c :: acc) rest

/-- The scheme and what follows its colon, if a colon comes before any `/`. -/
@[no_expose] def schemeEnd (xs : List Char) : Option (List Char × List Char) := schemeEndGo [] xs

private theorem schemeEndGo_acc (acc xs : List Char) :
    schemeEndGo acc xs = (schemeEndGo [] xs).map fun (s, r) => (acc.reverse ++ s, r) := by
  induction xs generalizing acc with
  | nil => simp [schemeEndGo]
  | cons c rest ih =>
    by_cases h1 : c = ':'
    · subst h1; simp [schemeEndGo]
    · by_cases h2 : c = '/'
      · subst h2; simp [schemeEndGo]
      · simp only [schemeEndGo.eq_4 _ c rest h1 h2]
        rw [ih (c :: acc), ih [c]]
        simp [Option.map_map, Function.comp_def, List.append_assoc]

@[simp] theorem schemeEnd_nil : schemeEnd [] = none := by rfl
@[simp] theorem schemeEnd_colon (rest : List Char) : schemeEnd (':' :: rest) = some ([], rest) := by rfl
@[simp] theorem schemeEnd_slash (rest : List Char) : schemeEnd ('/' :: rest) = none := by rfl

theorem schemeEnd_cons_ne {c : Char} (h1 : c ≠ ':') (h2 : c ≠ '/') (rest : List Char) :
    schemeEnd (c :: rest) = (schemeEnd rest).map fun (s, r) => (c :: s, r) := by
  simp only [schemeEnd, schemeEndGo.eq_4 _ c rest h1 h2]
  rw [schemeEndGo_acc]; simp

def parseHost : List Char → Option (Host × Option (List Char))
  | '[' :: rest =>
    match cut ']' rest with
    | (inside, some []) => (Ip.parse6 inside).map fun a => (.ip (.v6 a), none)
    | (inside, some (':' :: port)) => (Ip.parse6 inside).map fun a => (.ip (.v6 a), some port)
    | _ => none
  | cs =>
    let host := match Ip.parse4 (cut ':' cs).1 with
      | some a => Host.ip (.v4 a)
      | none => .name (String.ofList (cut ':' cs).1)
    some (host, (cut ':' cs).2)

def parseAuthority (cs : List Char) : Option Authority :=
  let (userinfo, hostPort) := match cut '@' cs with
    | (u, some hp) => (some u, hp)
    | (h, none) => (none, h)
  (parseHost hostPort).map fun (host, port) =>
    { userinfo := userinfo.map String.ofList, host, port := port.map String.ofList }

/-- The split of §3 and Appendix B, before the components are checked. -/
def parseRaw (cs : List Char) : Option Url :=
  let (beforeFragment, fragment) := cut '#' cs
  let (beforeQuery, query) := cut '?' beforeFragment
  let (scheme, hier) := match schemeEnd beforeQuery with
    | some (s, r) => (some s, r)
    | none => (none, beforeQuery)
  let rest : Option (Option Authority × List Char) := match hier with
    | '/' :: '/' :: r => (parseAuthority (breakSlash r).1).map fun a => (some a, (breakSlash r).2)
    | _ => some (none, hier)
  rest.map fun (authority, path) =>
    { scheme := scheme.map (String.ofList ∘ lower), authority, path := String.ofList path,
      query := query.map String.ofList, fragment := fragment.map String.ofList }

def Host.valid : Host → Bool
  | .ip _ => true
  | .name s => encoded isNameChar s.toList && (Ip.parse4 s.toList).isNone

def Authority.valid (a : Authority) : Bool :=
  a.userinfo.all (encoded isUserChar ·.toList) && a.host.valid && a.port.all (·.toList.all isDigit)

/-- The path's form for where it stands (§3.3): after an authority it is empty or starts with
`/`; without one it does not start with `//`; in a relative reference its first segment has no
colon. -/
def pathFits (u : Url) : Bool :=
  match u.authority with
  | some _ => u.path.toList.head?.all (· == '/')
  | none => u.path.toList.take 2 != ['/', '/']
      && (u.scheme.isSome || !(breakSlash u.path.toList).1.contains ':')

/-- The values `parse` returns, and `print` writes so that they read back. -/
def valid (u : Url) : Bool :=
  u.scheme.all (schemeOk ·.toList) && u.authority.all Authority.valid
    && encoded isPathChar u.path.toList && u.query.all (encoded isQueryChar ·.toList)
    && u.fragment.all (encoded isQueryChar ·.toList) && u.pathFits

def parse (s : String) : Option Url := (parseRaw s.toList).filter valid

/-! ### Removing dot segments (§5.2.4) -/

/-- Where `dots` is: at the start of the input, just after a `/`, or inside a segment (whose
characters so far are kept reversed, and which began after a `/` or at the start). -/
inductive Dots where
  | start
  | slash
  | seg (slash : Bool) (acc : List Char)

/-- RFC 3986 §5.2.4, one character at a time. The output buffer is a stack of pieces, the last
first: `(true, s)` is `/s`, and `(false, s)` is a first segment `s` with no `/` before it. -/
def dots : Dots → List Char → List (Bool × List Char) → List (Bool × List Char)
  | .start, '.' :: '.' :: '/' :: rest, out => dots .start rest out
  | .start, '.' :: '/' :: rest, out => dots .start rest out
  | .start, ['.'], out => out
  | .start, ['.', '.'], out => out
  | .start, [], out => out
  | .start, '/' :: rest, out => dots .slash rest out
  | .start, '.' :: '.' :: c :: rest, out => dots (.seg false [c, '.', '.']) rest out
  | .start, '.' :: c :: rest, out => dots (.seg false [c, '.']) rest out
  | .start, c :: rest, out => dots (.seg false [c]) rest out
  | .slash, '.' :: '/' :: rest, out => dots .slash rest out
  | .slash, ['.'], out => (true, []) :: out
  | .slash, '.' :: '.' :: '/' :: rest, out => dots .slash rest out.tail
  | .slash, ['.', '.'], out => (true, []) :: out.tail
  | .slash, [], out => (true, []) :: out
  | .slash, '/' :: rest, out => dots .slash rest ((true, []) :: out)
  | .slash, '.' :: '.' :: c :: rest, out => dots (.seg true [c, '.', '.']) rest out
  | .slash, '.' :: c :: rest, out => dots (.seg true [c, '.']) rest out
  | .slash, c :: rest, out => dots (.seg true [c]) rest out
  | .seg b acc, '/' :: rest, out => dots .slash rest ((b, acc.reverse) :: out)
  | .seg b acc, c :: rest, out => dots (.seg b (c :: acc)) rest out
  | .seg b acc, [], out => (b, acc.reverse) :: out

def piece : Bool × List Char → List Char
  | (true, s) => '/' :: s
  | (false, s) => s

def join (out : List (Bool × List Char)) : List Char := (out.reverse.map piece).flatten

def removeDotsChars (p : List Char) : List Char := join (dots .start p [])

def removeDots (p : String) : String := String.ofList (removeDotsChars p.toList)

/-! ### Resolution (§5.2.2) -/

/-- The path up to and including its last `/`. -/
def directory (p : List Char) : List Char := (p.reverse.dropWhile (· ≠ '/')).reverse

/-- §5.2.3. -/
def merge (base : Url) (path : String) : String :=
  if base.authority.isSome && base.path.isEmpty then "/" ++ path
  else String.ofList (directory base.path.toList ++ path.toList)

/-- The reference `r` resolved against `base` (§5.2.2, strict: a reference with a scheme is
absolute even when the scheme is the base's). -/
def resolve (base r : Url) : Url :=
  if r.scheme.isSome then { r with path := removeDots r.path }
  else if r.authority.isSome then { r with scheme := base.scheme, path := removeDots r.path }
  else if r.path.isEmpty then { base with query := r.query.or base.query, fragment := r.fragment }
  else if r.path.toList.head? = some '/' then
    { base with path := removeDots r.path, query := r.query, fragment := r.fragment }
  else { base with path := removeDots (merge base r.path), query := r.query, fragment := r.fragment }

/-- RFC 3986 §5.4: references and their targets, against the base `http://a/b/c/d;p?q`. -/
def resolveExamples : List (String × String) :=
  [("g:h", "g:h"), ("g", "http://a/b/c/g"), ("./g", "http://a/b/c/g"), ("g/", "http://a/b/c/g/"),
    ("/g", "http://a/g"), ("//g", "http://g"), ("?y", "http://a/b/c/d;p?y"),
    ("g?y", "http://a/b/c/g?y"), ("#s", "http://a/b/c/d;p?q#s"), ("g#s", "http://a/b/c/g#s"),
    ("g?y#s", "http://a/b/c/g?y#s"), (";x", "http://a/b/c/;x"), ("g;x", "http://a/b/c/g;x"),
    ("g;x?y#s", "http://a/b/c/g;x?y#s"), ("", "http://a/b/c/d;p?q"), (".", "http://a/b/c/"),
    ("./", "http://a/b/c/"), ("..", "http://a/b/"), ("../", "http://a/b/"),
    ("../g", "http://a/b/g"), ("../..", "http://a/"), ("../../", "http://a/"),
    ("../../g", "http://a/g"),
    ("../../../g", "http://a/g"), ("../../../../g", "http://a/g"), ("/./g", "http://a/g"),
    ("/../g", "http://a/g"), ("g.", "http://a/b/c/g."), (".g", "http://a/b/c/.g"),
    ("g..", "http://a/b/c/g.."), ("..g", "http://a/b/c/..g"), ("./../g", "http://a/b/g"),
    ("./g/.", "http://a/b/c/g/"), ("g/./h", "http://a/b/c/g/h"), ("g/../h", "http://a/b/c/h"),
    ("g;x=1/./y", "http://a/b/c/g;x=1/y"), ("g;x=1/../y", "http://a/b/c/y"),
    ("g?y/./x", "http://a/b/c/g?y/./x"), ("g?y/../x", "http://a/b/c/g?y/../x"),
    ("g#s/./x", "http://a/b/c/g#s/./x"), ("g#s/../x", "http://a/b/c/g#s/../x"),
    ("http:g", "http:g")]

/-- `r` resolved against `base`, both read with `parse`, printed; `none` unless `base` is
absolute (§5.1). -/
def resolveText (base r : String) : Option String :=
  ((parse base).filter (·.scheme.isSome)).bind fun b => (parse r).map fun r => (resolve b r).print

/-! ### Normalization (§6.2.2) -/

def hexValue (c : Char) : Nat := (Http.hexValue? c).getD 0

def upperHex (c : Char) : Char := if 'a' ≤ c && c ≤ 'f' then Char.ofNat (c.toNat - 32) else c

def pctGo (acc : List Char) : List Char → List Char
  | '%' :: h :: l :: rest =>
    if isHex h && isHex l then
      let c := Char.ofNat (hexValue h * 16 + hexValue l)
      if isUnreserved c then pctGo (c :: acc) rest
      else pctGo (upperHex l :: upperHex h :: '%' :: acc) rest
    else pctGo ('5' :: '2' :: '%' :: acc) (h :: l :: rest)
  | '%' :: rest => pctGo ('5' :: '2' :: '%' :: acc) rest
  | c :: rest => pctGo (c :: acc) rest
  | [] => acc.reverse

/-- Percent-encodings of unreserved characters decoded, the others' hex digits in uppercase
(§6.2.2.1, §6.2.2.2); a `%` that starts no encoding is encoded as `%25`. -/
def pct (cs : List Char) : List Char := pctGo [] cs

def lowerNameGo (acc : List Char) : List Char → List Char
  | '%' :: h :: l :: rest => lowerNameGo (l :: h :: '%' :: acc) rest
  | c :: rest => lowerNameGo (lowerChar c :: acc) rest
  | [] => acc.reverse

/-- Letters in lowercase, except the hex digits of percent-encodings. -/
def lowerName (cs : List Char) : List Char := lowerNameGo [] cs

def Host.normalize : Host → Host
  | .ip a => .ip a
  | .name s =>
    let norm := lowerName (pct s.toList)
    match Ip.parse4 norm with
    | some a => .ip (.v4 a)
    | none => .name (String.ofList norm)

def Authority.normalize (a : Authority) : Authority :=
  { a with userinfo := a.userinfo.map (String.ofList ∘ pct ∘ String.toList), host := a.host.normalize }

/-- A path whose dot segments mean nothing yet: a relative reference's relative path, which
resolution merges with its base's before it removes them. -/
def relativePath (u : Url) : Bool :=
  u.scheme.isNone && u.authority.isNone && u.path.toList.head? != some '/'

def normalizePath (u : Url) (p : List Char) : List Char :=
  if u.relativePath then pct p else removeDotsChars (pct p)

def normalize (u : Url) : Url where
  scheme := u.scheme.map (String.ofList ∘ lower ∘ String.toList)
  authority := u.authority.map Authority.normalize
  path := String.ofList (normalizePath u u.path.toList)
  query := u.query.map (String.ofList ∘ pct ∘ String.toList)
  fragment := u.fragment.map (String.ofList ∘ pct ∘ String.toList)

/-! ### Queries -/

/-- `application/x-www-form-urlencoded` as Go's `QueryEscape` writes it: unreserved bytes as they
are, a space as `+`, every other byte percent-encoded. -/
private def queryEscape (s : String) : String :=
  String.ofList (s.toUTF8.data.toList.flatMap fun b =>
    if b == 32 then ['+'] else Http.percentEncodeByte b)

@[no_expose] def encodeQuery (params : List (String × String)) : String :=
  "&".intercalate (params.map fun (k, v) => queryEscape k ++ "=" ++ queryEscape v)

/-- A query as `key=value` pairs separated by `&`, `+` read as a space; `none` if an escape is
malformed or a key or value is not UTF-8. Semicolons are kept as literal characters (not
separators), matching `Url.parse` and the WHATWG URL standard. An empty pair is skipped, and a
pair without `=` has value `""`. -/
def decodeQuery (q : String) : Option (List (String × String)) :=
  ((q.toList.splitOn '&').filter (· ≠ [])).mapM fun pair =>
    let (k, v) := match cut '=' pair with
      | (k, some v) => (k, v)
      | (k, none) => (k, [])
    do return (← Http.percentDecode (String.ofList k) true, ← Http.percentDecode (String.ofList v) true)

end Url

end Lanes
