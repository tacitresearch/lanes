/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.Oracle.Basic
import Lanes.Web.Http.CookieSound

/-!
Cookies against Go's `net/http`: a `Cookie` header as `Http.parseCookies` reads it, against
`http.ParseCookie`, and the `Set-Cookie` header `Cookie.header` writes, as `http.ParseSetCookie`
reads it. Ours for a `Set-Cookie` header is what RFC 6265 (5.2) has a browser store from it
(`Http.readSetCookie`, which reads back what `Cookie.header` writes: `readSetCookie_header`), its
attributes read as 5.2.1 to 5.2.6 say.
-/

namespace LanesTests.Oracle.Cookie

open Lanes Lanes.Http
open Lanes.Url (cut)

def pairsJson (pairs : List (String × String)) : Json :=
  .arr (pairs.map fun (n, v) => Json.mkObj [("name", .str n), ("value", .str v)]).toArray

/-- The attributes of a `Set-Cookie` header, as a browser reads them. -/
structure Read where
  path : String := ""
  domain : String := ""
  maxAge : Json := .null
  httpOnly : Bool := false
  secure : Bool := false
  sameSite : String := ""
  unparsed : Array String := #[]

def Read.attribute (r : Read) (attr : String) : Read :=
  let (name, value) := cut '=' attr.toList
  let v := String.ofList (value.getD [])
  match (String.ofList name).toLower with
  | "" => if attr.isEmpty then r else { r with unparsed := r.unparsed.push attr }
  | "path" => { r with path := v }
  | "domain" => { r with domain := v }
  | "max-age" =>
    match v.toNat? with
    | some n => { r with maxAge := (n : Json) }
    | none => { r with unparsed := r.unparsed.push attr }
  | "httponly" => { r with httpOnly := true }
  | "secure" => { r with secure := true }
  | "samesite" =>
    { r with sameSite := match v.toLower with
      | "lax" => "Lax" | "strict" => "Strict" | "none" => "None" | _ => "" }
  | _ => { r with unparsed := r.unparsed.push attr }

def setCookieJson (header : String) : Answer := do
  let (name, value, attrs) ← readSetCookie header
  let r := attrs.foldl Read.attribute {}
  return Json.mkObj [("name", .str name), ("value", .str value), ("path", .str r.path),
    ("domain", .str r.domain), ("maxAge", r.maxAge), ("httpOnly", .bool r.httpOnly),
    ("secure", .bool r.secure), ("sameSite", .str r.sameSite),
    ("unparsed", .arr (r.unparsed.map .str))]

def answer (c : Case) : Answer :=
  match c.op, String.fromUTF8? c.input with
  | "cookie", some s => some (pairsJson (parseCookies s))
  | "set-cookie", some s => setCookieJson s
  | _, _ => none

/-! What Go accepts in a `Cookie` header, for the known difference. -/

def goValueByte (c : Char) : Bool :=
  0x20 ≤ c.toNat && c.toNat < 0x7f && c != '"' && c != ';' && c != '\\'

/-- A value as Go accepts it, its double quotes, if it has both, left out of the check. -/
def goValue (raw : List Char) : Bool :=
  let inner := if 1 < raw.length && raw.head? == some '"' && raw.getLast? == some '"' then
      (raw.drop 1).dropLast
    else raw
  inner.all goValueByte

/-- Whether `http.ParseCookie` accepts the header: every piece between `;`, trimmed, has an `=`,
a token before it and a value Go accepts after it. -/
def goAccepts (s : String) : Bool :=
  let parts := (trimBlank s.toList).splitOn ';'
  parts != [[]] && parts.all fun part =>
    match cut '=' (trimBlank part) with
    | (name, some value) => token (String.ofList name) && goValue value
    | (_, none) => false

/-- A `Max-Age` past Go's `int`: Go leaves the attribute unparsed. -/
def bigMaxAge (ours go : Answer) : Bool :=
  let fields : List (String × Json) := match ours with
    | some (.obj fields) => fields.toList
    | _ => []
  match fields.lookup "maxAge" with
  | some (.num n) =>
    let kept := fields.filter fun f => f.1 != "maxAge" && f.1 != "unparsed"
    let unparsed : Json := .arr #[.str ("Max-Age=" ++ toString n.mantissa)]
    9223372036854775807 < n.mantissa
      && go == some (Json.mkObj (kept ++ [("maxAge", Json.null), ("unparsed", unparsed)]))
  | _ => false

def known (c : Case) (go : Answer) : Option String :=
  match c.op, String.fromUTF8? c.input with
  | "cookie", some s =>
    if go.isNone && !goAccepts s then
      some ("Go refuses the whole header for a piece RFC 6265 4.2.1 does not allow (no =, an empty "
        ++ "piece, a name that is not a token, a value outside cookie-octet); ours drops a piece with "
        ++ "no = or no name and keeps the others as written")
    else none
  | "set-cookie", _ =>
    if bigMaxAge (answer c) go then
      some "Go's int holds no Max-Age past 2^63 - 1 and leaves it unparsed; RFC 6265 5.2.2 reads any"
    else none
  | _, _ => none

/-! Cases -/

def tokenChars : List Char := "abcxyzABCXYZ019!#$%&'*+-.^_`|~".toList

def octetChars : List Char := "abcXYZ019!#$%&'()*+-./:<=>?@[]^_`{|}~".toList

def alphabet : List Char :=
  tokenChars ++ " \t=;\",\\é".toList ++ ['\x01', '\x7f', '\n', '\r']

def nameGen : Gen String := do
  match ← Gen.below 6 with
  | 0 => Gen.pick ["SID", "lang", "session", "__Host-session", "__Secure-id", "a"]
  | _ => return String.ofList (← Gen.list (1 + (← Gen.below 6)) (Gen.pick tokenChars))

def valueGen : Gen String := do
  match ← Gen.below 8 with
  | 0 => Gen.pick ["", "31d4d96e407aad42", "en-US", "a=b", "=="]
  | _ => return String.ofList (← Gen.list (← Gen.below 10) (Gen.pick octetChars))

def cookieHeaderGen : Gen String := do
  let pairs ← Gen.list (1 + (← Gen.below 4)) do
    let value ← valueGen
    let value ← if ← Gen.chance 15 then pure ("\"" ++ value ++ "\"") else pure value
    return (← nameGen) ++ "=" ++ value
  let seps ← pairs.mapM fun _ => Gen.pick ["; ", "; ", ";", " ; ", ";  "]
  let joined := String.join ((pairs.zip seps).map fun (p, sep) => sep ++ p)
  return (joined.drop 2).toString ++ (← Gen.pick ["", "", "", ";", " "])

def cookieGen : Gen Cookie := do
  let c : Cookie :=
    { name := ← nameGen, value := ← valueGen
      path := ← Gen.pick ["/", "/", "/a/b", "/x=y", "/~u"]
      domain := ← Gen.pick [none, none, some "example.com", some ".example.com", some "a.b-c.d"]
      maxAge_s := ← if ← Gen.chance 3 then Gen.pick [some 9223372036854775808, some 18446744073709551616]
        else Gen.pick [none, none, some 0, some 1, some 3600, some 34560000, some 9223372036854775807]
      httpOnly := ← Gen.chance 50, secure := ← Gen.chance 50
      sameSite := [SameSite.strict, .lax, .none].getD (← Gen.below 3) .lax }
  return if c.valid then c else { c with domain := none }

def case : Gen Case := do
  if ← Gen.chance 30 then return text (← cookieGen).header "set-cookie"
  let s ← cookieHeaderGen
  let s ← match ← Gen.below 10 with
    | 0 | 1 | 2 => Gen.mutate alphabet s
    | 3 => Gen.text alphabet 14
    | _ => pure s
  return text s "cookie"

def edges : List Case :=
  ["SID=31d4d96e407aad42; lang=en-US", "SID=31d4d96e407aad42", "a=\"b\"", "a=\"b", "a=b; ", "",
    " a=1 ;b=2 ", "a=1;;b=2", "=1", "a", "a b=1", "a =1", "a= 1", "a=1,2", "a=é", "a=b=c"].map
      (text · "cookie")
  ++ [({ name := "SID", value := "31d4d96e407aad42" } : Cookie),
      { name := "lang", value := "en-US", domain := some "example.com", maxAge_s := some 3600
        httpOnly := false, secure := false, sameSite := .none },
      ({ name := hostCookie "session" true, value := "x" } : Cookie).expired].map
    fun c => text c.header "set-cookie"

def tests : List (String × Bool) :=
  [ ("cookie oracle: a header written is read as written, attributes and all",
      setCookieJson ({ name := "a", value := "b", maxAge_s := some 0 } : Cookie).header
        == some (Json.mkObj [("name", .str "a"), ("value", .str "b"), ("path", .str "/"),
          ("domain", .str ""), ("maxAge", (0 : Nat)), ("httpOnly", .bool true),
          ("secure", .bool true), ("sameSite", .str "Lax"), ("unparsed", .arr #[])])),
    ("cookie oracle: Go's rules, as the known difference takes them",
      goAccepts "SID=31d4d96e407aad42; lang=en-US" && goAccepts "a=\"b\"" && goAccepts "a= 1"
        && !goAccepts "a=b;" && !goAccepts "" && !goAccepts "a b=1" && !goAccepts "a=\"b"
        && !goAccepts "a=é") ]

def package : Package where
  name := "cookie"
  edges := edges
  case := case
  answer := answer
  known := known

end LanesTests.Oracle.Cookie
