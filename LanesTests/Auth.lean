/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Testing.Unstored

/-! Cookies, signed tokens, password digests, failed attempts and sessions. -/

namespace LanesTests.Auth

open Lanes Lanes.Auth Lanes.Http

def key : Hmac.Key := .of "a key for tests, thirty-two bytes or more of it".toUTF8

def other : Hmac.Key := .of "another key, thirty-two bytes or more of it".toUTF8

def withCookie (header : String) : Request :=
  { method := .get, path := [], headers := [("cookie", header)] }

def cookieTests : List (String × Bool) :=
  let r := withCookie "theme=dark; session=abc.def=; empty="
  [ ("cookie: pairs of a header are read, a value keeps its =",
      r.cookie? "session" == some "abc.def=" && r.cookie? "theme" == some "dark"
        && r.cookie? "empty" == some "" && r.cookie? "missing" == none),
    ("cookie: every Cookie header is read",
      Request.cookie? { method := .get, path := [], headers := [("cookie", "a=1"), ("cookie", "b=2")] }
        "b" == some "2"),
    ("cookie: Set-Cookie names every attribute",
      (Response.empty.setCookie { name := "session", value := "v", maxAge_s := some 60 }).headers
        == [("set-cookie", "session=v; Path=/; Max-Age=60; HttpOnly; Secure; SameSite=Lax")]),
    ("cookie: a value that would add an attribute is not set",
      (Response.empty.setCookie { name := "session", value := "v; Domain=evil" }).headers == []),
    ("cookie: a Domain is named after the Path, and one that would add an attribute is not set",
      (Response.empty.setCookie { name := "grant", value := "v", domain := some "example.com" }).headers
        == [("set-cookie", "grant=v; Path=/; Domain=example.com; HttpOnly; Secure; SameSite=Lax")]
        && (Response.empty.setCookie
          { name := "grant", value := "v", domain := some "example.com; Max-Age=9" }).headers == []),
    ("cookie: a __Host- cookie with a Domain, which a browser would drop, is not set",
      (Response.empty.setCookie
        { name := hostCookie "session" true, value := "v", domain := some "example.com" }).headers
        == []),
    ("cookie: a name that is not a token is not set",
      (Response.empty.setCookie { name := "a b", value := "v" }).headers == []),
    ("cookie: a Secure cookie is named __Host-, one over plain HTTP is not",
      hostCookie "session" true == "__Host-session" && hostCookie "session" false == "session"
        && (Response.empty.setCookie { name := hostCookie "session" true, value := "v" }).headers
          == [("set-cookie", "__Host-session=v; Path=/; HttpOnly; Secure; SameSite=Lax")]),
    ("cookie: clearing sends an empty value that expires at once",
      (Response.empty.clearCookie { name := "session", value := "v", secure := false }).headers
        == [("set-cookie", "session=; Path=/; Max-Age=0; HttpOnly; SameSite=Lax")]),
    ("cookie: __Host- requires Secure and Path=/, __Secure- and SameSite=None require Secure",
      (Response.empty.setCookie { name := "__Host-s", value := "v", secure := false }).headers == []
        && (Response.empty.setCookie { name := "__Host-s", value := "v", path := "/app" }).headers == []
        && (Response.empty.setCookie { name := "__Secure-s", value := "v", secure := false }).headers == []
        && (Response.empty.setCookie { name := "s", value := "v", secure := false, sameSite := .none }).headers == []
        && (Response.empty.setCookie { name := "s", value := "v", secure := true, sameSite := .none }).headers
          == [("set-cookie", "s=v; Path=/; HttpOnly; Secure; SameSite=None")]),
    ("cookie: Cookie header names are matched case-insensitively",
      let req : Request := { method := .get, path := [], headers := [("Cookie", "a=1; b=2"), ("COOKIE", "c=3")] }
      req.cookie? "a" == some "1" && req.cookie? "b" == some "2" && req.cookie? "c" == some "3"),
    ("origin: a request from another site, with duplicate headers, or lacking both Origin and Sec-Fetch-Site is refused",
      let post (headers : List (String × String)) : Request :=
        { method := .post, path := [], headers }
      !(post [("origin", "https://evil.example")]).sameOrigin "http://127.0.0.1:8080"
        && !(post [("sec-fetch-site", "cross-site")]).sameOrigin "http://127.0.0.1:8080"
        && !(post [("origin", "http://127.0.0.1:8080"), ("origin", "https://evil.example")]).sameOrigin
          "http://127.0.0.1:8080"
        && !(post [("sec-fetch-site", "same-origin"), ("sec-fetch-site", "cross-site")]).sameOrigin
          "http://127.0.0.1:8080"
        && (post [("origin", "http://127.0.0.1:8080"), ("sec-fetch-site", "same-origin")]).sameOrigin
          "http://127.0.0.1:8080"
        && (post [("Origin", "http://127.0.0.1:8080")]).sameOrigin "http://127.0.0.1:8080"
        && (post [("Sec-Fetch-Site", "same-origin")]).sameOrigin "http://127.0.0.1:8080"
        && !(post []).sameOrigin "http://127.0.0.1:8080") ]

def keys : Keys := { current := ⟨1, key⟩ }

def otherKeys : Keys := { current := ⟨1, other⟩ }

def tokenTests : List (String × Bool) :=
  let token := sign keys { name := "session" } 2000 "7.alice"
  let flip (t : String) (i : Nat) :=
    String.ofList (t.toList.set i (if t.toList[i]? == some '0' then '1' else '0'))
  let rotated := keys.rotate ⟨2, other⟩
  [ ("token: a signed payload verifies before its expiry", verify keys { name := "session" } 1999 token == some "7.alice"),
    ("token: it reads v1, the key's id, the expiry, the tag and the payload",
      (token.splitOn ".").take 3 == ["v1", "1", "2000"] && (token.splitOn ".")[3]!.length == 64
        && token.endsWith ".7.alice"),
    ("token: an expired token does not, at its expiry or after",
      verify keys { name := "session" } 2000 token == none && verify keys { name := "session" } 3000 token == none),
    ("token: a changed expiry does not", verify keys { name := "session" } 0 (token.replace ".2000." ".9000.") == none),
    ("token: a changed payload does not", verify keys { name := "session" } 0 (token ++ "x") == none),
    ("token: a changed tag does not", verify keys { name := "session" } 0 (flip token 15) == none),
    ("token: another key's token does not", verify otherKeys { name := "session" } 0 token == none),
    ("token: a token naming a key id the keys do not have does not",
      verify keys { name := "session" } 0 (token.replace "v1.1." "v1.2.") == none),
    ("token: another version does not", verify keys { name := "session" } 0 (token.replace "v1." "v2.") == none),
    ("token: a token for another purpose does not", verify keys { name := "form" } 0 token == none),
    ("token: with a zero byte in a purpose, which `Purpose` refuses, two purposes would share a message",
      (message "a\x00b" "c").data == (message "a" "b\x00c").data
        && decide ('\x00' ∈ "a\x00b".toList)),
    ("token: a payload without a tag does not", verify keys { name := "session" } 0 "7.alice" == none),
    ("token: after a rotation, a token of the old key verifies and new ones are of the new key",
      verify rotated { name := "session" } 0 token == some "7.alice"
        && (sign rotated { name := "session" } 2000 "7.alice").startsWith "v1.2.2000."
        && verify rotated { name := "session" } 0 (sign rotated { name := "session" } 2000 "7.alice") == some "7.alice"
        && verify keys { name := "session" } 0 (sign rotated { name := "session" } 2000 "7.alice") == none),
    ("token: once the old key is dropped, its tokens do not verify",
      verify { current := ⟨2, other⟩ } { name := "session" } 0 token == none),
    ("token: a form token is checked, and another session's is refused",
      checkForm keys token (formToken keys token)
        && (formToken keys token).startsWith "v1.1."
        && !checkForm keys token (formToken keys (sign keys { name := "session" } 2000 "8.alice"))
        && !checkForm keys token ""),
    ("token: a form token of the old key passes after a rotation, and none after the key is dropped",
      checkForm rotated token (formToken keys token)
        && !checkForm { current := ⟨2, other⟩ } token (formToken keys token)),
    ("token: form tokens use a distinct MAC domain from application tokens, even for purpose \"form\"",
      let formPayload := formHead 1 ++ "." ++ token
      formMessage formPayload != message "form" formPayload
        && formTag key formPayload != tag key "form" formPayload
        && !checkForm keys token (sign keys { name := "form" } 2000 token)),
    ("token: v2 nonces and ciphertexts separate scope from plaintext across zero bytes",
      let p : Purpose := { name := "flash" }
      let ad1 := boxAd 1 2000 p "a"
      let ad2 := boxAd 1 2000 p "a\x00b"
      let pl1 := "b\x00c".toUTF8
      let pl2 := "c".toUTF8
      let t1 := box keys p 2000 pl1 "a"
      let t2 := box keys p 2000 pl2 "a\x00b"
      boxNonceInput ad1 pl1 != boxNonceInput ad2 pl2
        && (boxNonce key ad1 pl1).bytes != (boxNonce key ad2 pl2).bytes
        && t1 != t2
        && unbox? keys p 1999 t1 "a" == some pl1
        && unbox? keys p 1999 t2 "a\x00b" == some pl2
        && unbox? keys p 1999 t1 "a\x00b" == none),
    ("box: a typed value opens for its purpose and scope, before expiry, across a rotation",
      let b : Box (List Nat × String) := ⟨{ name := "prefs" }⟩
      let elsewhere : Box (List Nat × String) := ⟨{ name := "other" }⟩
      let v := ([1, 2, 3], "dark \"theme\"")
      match b.box keys 2000 v "s" with
      | some t =>
        b.unbox? keys 1999 t "s" == some v && b.unbox? rotated 1999 t "s" == some v
          && b.unbox? keys 2000 t "s" == none && b.unbox? keys 1999 t "" == none
          && b.unbox? keys 1999 t "s2" == none && elsewhere.unbox? keys 1999 t "s" == none
          && b.unbox? otherKeys 1999 t "s" == none
          && unbox? keys b.purpose 1999 t "s" == some (Json.text v).toUTF8
      | none => false),
    ("box: a value whose token would pass 3800 bytes is refused, and one at the bound is made",
      let b : Box String := ⟨{ name := "flash" }⟩
      let sized (n : Nat) := (Auth.box keys b.purpose 2000 (Json.text (String.ofList (List.replicate n 'x'))).toUTF8).utf8ByteSize
      let made (n : Nat) := (b.box keys 2000 (String.ofList (List.replicate n 'x'))).isSome
      let ns := List.range 40 |>.map (· + 2795)
      ns.all (fun n => made n == decide (sized n ≤ box_max))
        && ns.any made && ns.any (! made ·)
        && ns.any (fun n => made n && !made (n + 1) && sized n ≤ 3800 && 3800 < sized (n + 1))
        && box_max == 3800 && b.unbox? keys 0 (String.ofList (List.replicate 3801 'v')) == none),
    ("flash: a notice under the bound is set and reads back; one past it, by JSON escaping too, is refused",
      let cfg : Flash.Config := {}
      let set (msg : String) := Flash.set keys cfg 0 msg (Response.empty 303)
      let value? (r : Response) := (((r.header? "set-cookie").getD "").splitOn "; ").headD ""
        |>.dropPrefix? s!"{Flash.cookieName cfg}="
      ((set "Saved.").bind value? |>.bind fun v =>
          let req : Request := { method := .get, path := [], headers := [("cookie", s!"{Flash.cookieName cfg}={v}")] }
          Flash.read keys cfg 299 req) == some "Saved."
        && (set (String.ofList (List.replicate 1500 'x'))).isSome
        && (set (String.ofList (List.replicate 4000 'x'))).isNone
        && (set (String.ofList (List.replicate 1500 '\x01'))).isNone) ]

def password : Password := { cost := { ops := 1, mem_kib := 64 }, pepper := "pepper".toUTF8 }

def loginTests : List (String × Bool) :=
  [ ("attempts: the limit-th failure locks, and success does not unlock",
      let a := ((({} : Attempts).fail 3).fail 3)
      !a.locked && (a.fail 3).locked && (a.fail 3).succeed.locked && ((a.fail 3).fail 3).failures == 3) ]

def salt16 (b : UInt8) : {s : ByteArray // s.size = 16} :=
  ⟨⟨(List.replicate 16 b).toArray⟩, by simp [ByteArray.size]⟩

def hashTests : List (String × Bool) :=
  let stored? := (password.hash (salt16 7).1 (salt16 7).2 "correct horse").map Stored.phc
  let raised : Password := { password with cost := { ops := 2, mem_kib := 64 } }
  let repeppered : Password := { password with pepper := "another pepper".toUTF8 }
  [ ("password: a hash verifies its password, and no other",
      stored?.any fun stored =>
        password.verify "correct horse" stored == .ok
          && password.verify "correct horsf" stored == .wrong),
    ("password: it is a PHC string of its cost and salt, which reads back",
      stored?.any fun stored =>
        stored.text.startsWith "$argon2id$v=19$m=64,t=1,p=1$BwcHBwcHBwcHBwcHBwcHBw$"
          && Stored.read? stored.text == some stored),
    ("password: after the cost is raised, it still verifies, and asks to be hashed again",
      stored?.any fun stored =>
        raised.verify "correct horse" stored == .rehash
          && raised.verify "wrong" stored == .wrong),
    ("password: changing the pepper rejects a PHC hash made with another pepper",
      stored?.any fun stored => repeppered.verify "correct horse" stored == .wrong),
    ("password: with empty pepper, a PHC hash matches unpeppered Argon2id verification",
      let plain : Password := { password with pepper := .empty }
      (plain.hash (salt16 7).1 (salt16 7).2 "correct horse").any fun phc =>
        phc.check "correct horse".toUTF8 && plain.verify "correct horse" (.phc phc) == .ok
          && password.verify "correct horse" (.phc phc) == .wrong),
    ("password: a stored value that is not a valid PHC string does not read",
      Stored.read? "$argon2i$v=19$m=64,t=1,p=1$BwcHBwcHBwcHBwcHBwcHBw$AAAA" == none
        && Stored.read? "$argon2id$v=19$m=64,t=1,p=1$c2hvcnQ$AAAA" == none
        && Stored.read? "$argon2id$v=19$m=4,t=1,p=1$BwcHBwcHBwcHBwcHBwcHBw$AAAA" == none
        && Stored.read? "$argon2id$v=19$m=64,t=0,p=1$BwcHBwcHBwcHBwcHBwcHBw$AAAA" == none
        && Stored.read? "$argon2id$v=19$m=2097152,t=1,p=1$BwcHBwcHBwcHBwcHBwcHBw$AAAA" == none
        && Stored.read? "$argon2id$v=19$m=64,t=65,p=1$BwcHBwcHBwcHBwcHBwcHBw$AAAA" == none
        && Stored.read? "$argon2id$v=19$m=256,t=1,p=17$BwcHBwcHBwcHBwcHBwcHBw$AAAA" == none
        && Stored.read? "$argon2id$v=19$t=1,m=64,p=1$BwcHBwcHBwcHBwcHBwcHBw$AAAA" == none
        && Stored.read? "zz" == none),
    ("password: a hash prints its cost only",
      stored?.any fun stored =>
        match stored with | .phc p => reprStr p == "<argon2id m=64,t=1,p=1>"),
    ("password: two hashes of one password under two salts differ",
      stored?.isSome && stored? != (password.hash (salt16 8).1 (salt16 8).2 "correct horse").map Stored.phc),
    ("secret: constant-time equality agrees with value equality",
      (⟨"abc"⟩ : Secret) == ⟨"abc"⟩ && (⟨"abc"⟩ : Secret) != ⟨"abd"⟩
        && (⟨"abc"⟩ : Secret) != ⟨"ab"⟩) ]

private structure AuthTestDb where
  failures : Db.TableMap String Rows.AttemptsRow := {}
  sessions : Db.TableMap Int64 Rows.SessionRow := {}
  singleUseTokens : Db.TableMap String Rows.SingleUseTokenRow := {}
  deriving DecidableEq

private instance : Db.DbState AuthTestDb := .vacuous _

private def failuresRef (cfg : Rows.Failures.Config) : Db.TableRef AuthTestDb String Rows.AttemptsRow where
  codec := Rows.Failures.tableCodec cfg
  getMap := (·.failures)
  setMap := fun db m => { db with failures := m }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl
  stores_get _ _ h := h.elim
  stores_set _ _ _ _ h _ _ _ := h.elim

private def sessionsRef (cfg : Rows.Sessions.Config) : Db.TableRef AuthTestDb Int64 Rows.SessionRow where
  codec := Rows.Sessions.tableCodec cfg
  getMap := (·.sessions)
  setMap := fun db m => { db with sessions := m }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl
  stores_get _ _ h := h.elim
  stores_set _ _ _ _ h _ _ _ := h.elim

private def singleUseTokensRef (cfg : Rows.SingleUseTokens.Config := {}) :
    Db.TableRef AuthTestDb String Rows.SingleUseTokenRow where
  codec := Rows.SingleUseTokens.tableCodec cfg
  getMap := (·.singleUseTokens)
  setMap := fun db m => { db with singleUseTokens := m }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl
  stores_get _ _ h := h.elim
  stores_set _ _ _ _ h _ _ _ := h.elim

private def runAuth {eff : Db.Effect} {α : Type} (t : Db.DbM eff AuthTestDb String α)
    (db : AuthTestDb) : Except String (α × AuthTestDb) :=
  (t.run {} (fun _ => 0) 0 db).map fun (a, db', _) => (a, db')

/-- A session's holder, which a live route reads, answers as `accepts` does on the same rows. -/
def holderTests : List (String × Bool) :=
  let scfg : Rows.Sessions.Config := { idle_s := 10, absolute_s := 100, touch_s := 3 }
  let sref := sessionsRef scfg
  let start : AuthTestDb := {}
  let both (db : AuthTestDb) (id t : Int64) : Option (Option String × Option String) :=
    match runAuth (Rows.Sessions.holder (eff := .read) scfg sref id t) db,
          runAuth (Rows.Sessions.accepts scfg sref id t) db with
    | .ok (h, _), .ok (a, _) => some (h, a)
    | _, _ => none
  let cases : Except String (List (Option (Option String × Option String))) := do
    let (_, db0) ← runAuth (Rows.Sessions.create sref 7 "ada" 0) start
    let (_, used5) ← runAuth (Rows.Sessions.accepts scfg sref 7 5) db0
    let used90 ← (List.range 10).foldlM (init := db0) fun db i =>
      (·.2) <$> runAuth (Rows.Sessions.accepts scfg sref 7 (Int64.ofNat ((i + 1) * 9))) db
    let (_, closed) ← runAuth (Rows.Sessions.close sref 7) used5
    return [0, 3, 5, 14, 15, 30].map (both used5 7 ·) ++ [99, 100].map (both used90 7 ·)
      ++ [both closed 7 6, both used5 8 6]
  let alike := fun (c : Option (Option String × Option String)) => c.any fun (h, a) => h == a
  let holds := fun (c : Option (Option String × Option String)) => (c.map (·.1)).join
  [("auth rows: a session's holder answers as accepts does: before its last use, after it, at its idle and "
      ++ "absolute ends, closed and unknown",
    match cases with
    | .ok cs => cs.length == 10 && cs.all alike
        && cs.map holds == [some "ada", some "ada", some "ada", some "ada", none, none, some "ada", none, none, none]
    | .error _ => false)]

/-- Failed log-ins and sessions as rows, on `DbM` (`Lanes/Web/Auth/Rows.lean`). -/
def rowTests : List (String × Bool) :=
  let fcfg : Rows.Failures.Config := { limit := 2, lockout_s := 60 }
  let scfg : Rows.Sessions.Config := { idle_s := 10, absolute_s := 100, touch_s := 3 }
  let fref := failuresRef fcfg
  let sref := sessionsRef scfg
  let start : AuthTestDb := {}
  let failures := runAuth (do
    let a ← Rows.Failures.failed fcfg fref "ada" 100
    let b ← Rows.Failures.failed fcfg fref "ada" 105
    let other ← Rows.Failures.locked fcfg fref "bob" 105
    Rows.Failures.succeeded fcfg fref "ada" 110
    let still ← Rows.Failures.locked fcfg fref "ada" 110
    Rows.Failures.unlock fref "ada"
    let after ← Rows.Failures.locked fcfg fref "ada" 110
    pure (a.locked, b.locked, other, still, after)) start
  let cooldown := runAuth (do
    let _ ← Rows.Failures.failed fcfg fref "ada" 100
    let _ ← Rows.Failures.failed fcfg fref "ada" 105
    let before ← Rows.Failures.locked fcfg fref "ada" 164
    -- Repeated attacker failures during the active lockout must NOT extend lockedAt_s past 105.
    let _ ← Rows.Failures.failed fcfg fref "ada" 150
    let stillAt164 ← Rows.Failures.locked fcfg fref "ada" 164
    let expiredAt165 ← Rows.Failures.locked fcfg fref "ada" 165
    -- A single failure after expiry resets the count to 1 (unlocked) rather than staying locked.
    let afterExpFail ← Rows.Failures.failed fcfg fref "ada" 165
    let lockedAfterOne ← Rows.Failures.locked fcfg fref "ada" 165
    Rows.Failures.succeeded fcfg fref "ada" 166
    let reset ← Rows.Failures.readRow fref "ada"
    pure (before, stillAt164, expiredAt165, afterExpFail.failures, afterExpFail.locked,
      lockedAfterOne, reset.attempts.failures, reset.attempts.locked)) start
  let sessions := runAuth (do
    let opened ← Rows.Sessions.create sref 7 "ada" 0
    let again ← Rows.Sessions.create sref 7 "eve" 0
    let used ← Rows.Sessions.accepts scfg sref 7 5
    let idle ← Rows.Sessions.accepts scfg sref 7 30
    let _ ← Rows.Sessions.create sref 8 "ada" 30
    Rows.Sessions.close sref 8
    let closed ← Rows.Sessions.accepts scfg sref 8 31
    pure (opened, again, used, idle, closed)) start
  let touched : Except String (Bool × Option String × Option String × Option String × Option String
      × Option Int64) := do
    let (_, db0) ← runAuth (Rows.Sessions.create sref 7 "ada" 0) start
    let (near, db1) ← runAuth (Rows.Sessions.accepts scfg sref 7 3) db0
    let ((far, close, used, over), _) ← runAuth (do
      let far ← Rows.Sessions.accepts scfg sref 7 5
      let close ← Rows.Sessions.accepts scfg sref 7 7
      let row ← sref.get 7
      let over ← Rows.Sessions.accepts scfg sref 7 15
      pure (far, close, row.map Rows.SessionRow.used_s, over)) db1
    return (decide (db1 = db0), near, far, close, over, used)
  let over : Except String (Option String × Option String × Option String × Option String
      × Option String) := do
    let (_, db0) ← runAuth (Rows.Sessions.create sref 7 "ada" 0) start
    let (_, used5) ← runAuth (Rows.Sessions.accepts scfg sref 7 5) db0
    let (before, _) ← runAuth (Rows.Sessions.accepts scfg sref 7 14) used5
    let (at15, db1) ← runAuth (Rows.Sessions.accepts scfg sref 7 15) used5
    let ((again, lagging, noTime), _) ← runAuth (do
      let again ← Rows.Sessions.accepts scfg sref 7 14
      let lagging ← Rows.Sessions.accepts scfg sref 7 6
      let noTime ← Rows.Sessions.accepts scfg sref 7 0
      pure (again, lagging, noTime)) db1
    return (before, at15, again, lagging, noTime)
  let absolute : Except String (Option String × Option String × Option String) := do
    let (_, db0) ← runAuth (Rows.Sessions.create sref 7 "ada" 0) start
    let used90 ← (List.range 10).foldlM (init := db0) fun db i =>
      (·.2) <$> runAuth (Rows.Sessions.accepts scfg sref 7 (Int64.ofNat ((i + 1) * 9))) db
    let (before, _) ← runAuth (Rows.Sessions.accepts scfg sref 7 99) used90
    let (at100, db1) ← runAuth (Rows.Sessions.accepts scfg sref 7 100) used90
    let (again, _) ← runAuth (Rows.Sessions.accepts scfg sref 7 99) db1
    return (before, at100, again)
  let times : List Int64 := [0, 6, 31, 1000]
  let framed : Except String (List (Option String) × List (Option String) × Option String) := do
    let (_, refused) ← runAuth (do
      let _ ← Rows.Sessions.create sref 7 "ada" 0
      let _ ← Rows.Sessions.create sref 8 "ada" 0
      let _ ← Rows.Sessions.accepts scfg sref 7 30
      Rows.Sessions.close sref 8) start
    let (_, later) ← runAuth (do
      let _ ← Rows.Failures.failed fcfg fref "ada" 31
      let _ ← Rows.Sessions.create sref 9 "ada" 31
      let _ ← Rows.Sessions.accepts scfg sref 9 35
      let _ ← Rows.Sessions.accepts scfg sref 7 31
      Rows.Sessions.close sref 9) refused
    let over ← times.mapM fun t => (·.1) <$> runAuth (Rows.Sessions.accepts scfg sref 7 t) later
    let closed ← times.mapM fun t => (·.1) <$> runAuth (Rows.Sessions.accepts scfg sref 8 t) later
    let (opened, _) ← runAuth (do
      let _ ← Rows.Sessions.create sref 7 "eve" 40
      Rows.Sessions.accepts scfg sref 7 41) later
    return (over, closed, opened)
  let lockFramed := runAuth (do
    Rows.Failures.unlock fref "ada"
    let a ← Rows.Failures.failed fcfg fref "ada" 10
    let _ ← Rows.Failures.failed fcfg fref "bob" 10
    let _ ← Rows.Sessions.create sref 7 "ada" 0
    Rows.Failures.succeeded fcfg fref "bob" 11
    Rows.Failures.unlock fref "bob"
    let b ← Rows.Failures.failed fcfg fref "ada" 12
    let _ ← Rows.Failures.failed fcfg fref "bob" 12
    Rows.Sessions.close sref 7
    let still ← Rows.Failures.locked fcfg fref "ada" 12
    let bob ← Rows.Failures.locked fcfg fref "bob" 12
    pure (a.locked, b.locked, still, bob)) start
  let lifetime (cfg : Rows.Sessions.Config) (opened_s now_s : Int64) : Except String (Option String × Bool) := do
    let ref := sessionsRef cfg
    let (_, db0) ← runAuth (Rows.Sessions.create ref 7 "ada" opened_s) {}
    let (a, db1) ← runAuth (Rows.Sessions.accepts cfg ref 7 now_s) db0
    return (a, decide (db1 = db0))
  let last : Int64 := Int64.ofNat (2 ^ 63 - 1)
  let bound : Rows.Sessions.Bound AuthTestDb := { limits := scfg, ref := sref }
  let task : Db.PruneTask AuthTestDb String := bound.pruneTask 2500
  let scheduled : Except String Bool := do
    let (_, db) ← runAuth (Rows.Sessions.create sref 7 "ada" 0) start
    let some cut := task.cutoff? 100000 | return false
    let (removed, same) ← runAuth (task.run cut) db
    let some later := task.cutoff? 101000 | return false
    let (removedLater, empty) ← runAuth (task.run later) same
    let (after, _) ← runAuth (bound.holder (eff := .read) 7 0) empty
    return removed == 0 && same == db && removedLater == 1 && after.isNone
  [ ("auth rows: scheduled cleanup uses the absolute lifetime and a strict start-time cutoff",
      task.interval_ms == 2500 && task.cutoff? 99999 == none && task.cutoff? 100001 == some 1
        && (scheduled matches .ok true)),
    ("auth rows: a session refused as over, and one closed, are refused at every time after transactions on other rows; opened again, the id is let in",
      framed matches .ok ([none, none, none, none], [none, none, none, none], some "eve")),
    ("auth rows: failures of other accounts and writes of sessions between an account's two failures do not keep it from locking, or unlock it",
      lockFramed matches .ok ((false, true, true, false), _)),
    ("auth rows: a lifetime of 0 lets nobody in; one of Int64's greatest value, and one more, last to the greatest time and do not wrap",
      lifetime { idle_s := 0 } 5 5 matches .ok (none, _)
        && lifetime { absolute_s := 0 } 5 5 matches .ok (none, _)
        && lifetime { idle_s := 2 ^ 63 - 1, absolute_s := 2 ^ 63 - 1 } 1 last matches .ok (some "ada", _)
        && lifetime { idle_s := 2 ^ 63, absolute_s := 2 ^ 63 } 1 last matches .ok (some "ada", _)
        && lifetime { idle_s := 2 ^ 63 - 2, absolute_s := 2 ^ 63 } 1 last matches .ok (none, _)),
    ("auth rows: with touch_s 0 every later use is written; at Int64's greatest value, and one more, none is",
      lifetime { touch_s := 0 } 0 1 matches .ok (some "ada", false)
        && lifetime { touch_s := 2 ^ 63 - 1 } 0 5 matches .ok (some "ada", true)
        && lifetime { touch_s := 2 ^ 63 } 0 5 matches .ok (some "ada", true)),
    ("auth rows: the second failure locks the account, a success leaves it locked, unlock unlocks",
      match failures with
      | .ok ((false, true, false, true, false), _) => true
      | _ => false),
    ("auth rows: lockout expires automatically after lockout_s and repeated failures do not extend it",
      match cooldown with
      | .ok ((true, true, false, 1, false, false, 0, false), _) => true
      | _ => false),
    ("auth rows: a session id is taken once; a session lets in its user until idle; a closed one nobody",
      match sessions with
      | .ok ((true, false, some "ada", none, none), _) => true
      | _ => false),
    ("auth rows: a use within touch_s of the one last written writes nothing; the session ends idle_s after that one",
      match touched with
      | .ok (quiet, some "ada", some "ada", some "ada", none, used) => quiet && used == some 5
      | _ => false),
    ("auth rows: a session is let in a second before idle_s after its last use, refused at it, and at no earlier time after",
      match over with
      | .ok (some "ada", none, none, none, none) => true
      | _ => false),
    ("auth rows: a session in use is let in a second before absolute_s after it began, refused at it, and not again",
      match absolute with
      | .ok (some "ada", none, none) => true
      | _ => false),
    ("auth rows: Failures.succeeded writes nothing when absent or already at 0 failures, and resets when > 0",
      let check : Except String (Bool × Bool × Bool × Nat) := do
        let (_, dbEmpty) ← runAuth (Rows.Failures.succeeded fcfg fref "ada" 10) start
        let (_, dbOne) ← runAuth (Rows.Failures.failed fcfg fref "ada" 10) start
        let (_, dbReset) ← runAuth (Rows.Failures.succeeded fcfg fref "ada" 11) dbOne
        let (_, dbZero) ← runAuth (Rows.Failures.succeeded fcfg fref "ada" 12) dbReset
        let (a, _) ← runAuth (Rows.Failures.readRow (eff := .read) fref "ada") dbZero
        return (decide (dbEmpty = start), decide (dbReset ≠ dbOne), decide (dbZero = dbReset), a.attempts.failures)
      match check with
      | .ok (true, true, true, 0) => true
      | _ => false),
    ("auth rows: Failures and Sessions tables name their account column `account`, not SQL reserved `user`",
      (Rows.Failures.table fcfg).table.columns.map (·.name) == ["account", "failures", "locked", "locked_at_s"]
        && (Rows.Sessions.table scfg).table.columns.map (·.name) == ["id", "account", "started_s", "used_s"]) ]

/-- A cookie of a session's name, kept for a minute unless `lifetime` says otherwise. -/
def sealedSession (secure : Bool) (lifetime : Http.CookieLifetime := .maxAge 60) :
    Http.SealedCookie String :=
  { box := ⟨{ name := "tests-session" }⟩, name := "session", secure, lifetime }

def sealedTests : List (String × Bool) :=
  let made := (sealedSession true).make keys 100 60 "ann"
  let carrying (c : Option Cookie) : Request :=
    { method := .get, path := [], headers := (c.map fun c => ("cookie", s!"{c.name}={c.value}")).toList }
  [ ("sealed cookie: made over HTTPS it is `__Host-`, Secure, HttpOnly, Lax, kept as long as its seal",
      made.map (fun c => (c.name, c.secure, c.httpOnly, c.sameSite, c.maxAge_s, c.path, c.domain))
          == some ("__Host-session", true, true, .lax, some 60, "/", none)
        && made.all (·.valid)
        && ((sealedSession false).make keys 100 60 "ann").map (fun c => (c.name, c.secure))
          == some ("session", false)),
    ("sealed cookie: it reads back until it expires, and not after, nor under other keys",
      (sealedSession true).read keys 159 (carrying made) == some "ann"
        && (sealedSession true).read keys 160 (carrying made) == none
        && (sealedSession true).read otherKeys 120 (carrying made) == none
        && (sealedSession false).read keys 120 (carrying made) == none),
    ("sealed cookie: one kept for the browser's session has no Max-Age, and its clear still expires it",
      let c := (sealedSession true .browserSession).make keys 100 60 "ann"
      c.map (·.maxAge_s) == some none
        && c.all (fun c => (c.header.splitOn "Max-Age").length == 1)
        && (sealedSession true .browserSession).clear.maxAge_s == some 0),
    ("sealed cookie: a value whose token passes `box_max` makes none, and the clear expires it",
      ((sealedSession true).make keys 100 60 (String.ofList (List.replicate 4000 'x'))).isNone
        && (sealedSession true).clear.maxAge_s == some 0 && (sealedSession true).clear.value == ""
        && (sealedSession true).clear.name == "__Host-session") ]

def singleUseTokenTests : List (String × Bool) :=
  let ref := singleUseTokensRef {}
  let start : AuthTestDb := {}
  let flow : Except String (Bool × Bool × Option Rows.SingleUseTokenRow × Option Rows.SingleUseTokenRow ×
      Option Rows.SingleUseTokenRow × Option Rows.SingleUseTokenRow × Option Rows.SingleUseTokenRow ×
      Option Rows.SingleUseTokenRow × Option Rows.SingleUseTokenRow × Nat × Bool × Bool) := do
    let (ok1, db1) ← runAuth (Rows.SingleUseTokens.issue ref "h1" "password-reset" "ada" 1000 (some "p1")) start
    let (dup, db2) ← runAuth (Rows.SingleUseTokens.issue ref "h1" "password-reset" "ada" 1000 (some "p1")) db1
    -- Wrong purpose returns none and does not consume the token
    let (wrongPurp, db3) ← runAuth (Rows.SingleUseTokens.claim ref "h1" "email-verify" 500) db2
    -- Valid claim returns the row and deletes it
    let (claimed, db4) ← runAuth (Rows.SingleUseTokens.claim ref "h1" "password-reset" 999) db3
    -- Second claim fails
    let (second, db5) ← runAuth (Rows.SingleUseTokens.claim ref "h1" "password-reset" 999) db4
    -- Explicit empty payload (`some ""`) is distinct from absent payload (`none`)
    let (_, db5a) ← runAuth (Rows.SingleUseTokens.issue ref "hEmpty" "email-verify" "ada" 1000 (some "")) db5
    let (claimedEmpty, db5b) ← runAuth (Rows.SingleUseTokens.claim ref "hEmpty" "email-verify" 500) db5a
    let (_, db5c) ← runAuth (Rows.SingleUseTokens.issue ref "hNone" "email-verify" "ada" 1000 none) db5b
    let (claimedNone, db5d) ← runAuth (Rows.SingleUseTokens.claim ref "hNone" "email-verify" 500) db5c
    -- Expired token at exact boundary (now_s == expiresAt_s) and past expiry fails
    let (_, db6) ← runAuth (Rows.SingleUseTokens.issue ref "h2" "email-verify" "bob" 1000) db5d
    let (atExp, db7) ← runAuth (Rows.SingleUseTokens.claim ref "h2" "email-verify" 1000) db6
    let (_, db8) ← runAuth (Rows.SingleUseTokens.issue ref "h3" "email-verify" "carol" 1000) db7
    let (pastExp, db9) ← runAuth (Rows.SingleUseTokens.claim ref "h3" "email-verify" 1001) db8
    -- Prune removes expiresAt_s < cutoff_s and keeps expiresAt_s >= cutoff_s
    let (_, db10) ← runAuth (Rows.SingleUseTokens.issue ref "old" "reset" "a" 999) db9
    let (_, db11) ← runAuth (Rows.SingleUseTokens.issue ref "eq" "reset" "b" 1000) db10
    let (_, db12) ← runAuth (Rows.SingleUseTokens.issue ref "fresh" "reset" "c" 1500) db11
    let (pruned, db13) ← runAuth (Rows.SingleUseTokens.pruneBefore ref 1000) db12
    return (ok1, dup, wrongPurp, claimed, second, claimedEmpty, claimedNone, atExp, pastExp, pruned,
      db13.singleUseTokens.contains "old",
      db13.singleUseTokens.contains "eq" && db13.singleUseTokens.contains "fresh")
  let codec := Rows.SingleUseTokens.table {}
  let rNone : Rows.SingleUseTokenRow := { tokenHash := "k", purpose := "p", subject := "s", payload := none, expiresAt_s := 10 }
  let rEmpty : Rows.SingleUseTokenRow := { tokenHash := "k", purpose := "p", subject := "s", payload := some "", expiresAt_s := 10 }
  [ ("single-use tokens: issue once, wrong purpose leaves intact, claim once, optional payload distinct from empty, reject replay & expiry, prune",
      match flow with
      | .ok (true, false, none, some row, none, some rowEmpty, some rowNone, none, none, 1, false, true) =>
        row.tokenHash == "h1" && row.purpose == "password-reset" && row.subject == "ada"
          && row.payload == some "p1" && row.expiresAt_s == 1000
          && rowEmpty.payload == some "" && rowNone.payload == none
          && codec.ofRow (codec.toRow rNone) == some rNone
          && codec.ofRow (codec.toRow rEmpty) == some rEmpty
          && codec.toRow rNone != codec.toRow rEmpty
      | _ => false) ]

def totpTests : List (String × Bool) :=
  -- Official RFC 6238 Appendix B test vectors (T0 = 0, X = 30, 8 digits)
  let secretSha1   := "12345678901234567890".toUTF8
  let secretSha256 := "12345678901234567890123456789012".toUTF8
  let secretSha512 := "1234567890123456789012345678901234567890123456789012345678901234".toUTF8
  let cfg1   : Totp.Config := { algorithm := .sha1,   digits := 8, period_s := 30, window := 1 }
  let cfg256 : Totp.Config := { algorithm := .sha256, digits := 8, period_s := 30, window := 1 }
  let cfg512 : Totp.Config := { algorithm := .sha512, digits := 8, period_s := 30, window := 1 }
  let rfcVectors : List (Nat × String × String × String) :=
    [ (59,          "94287082", "46119246", "90693936"),
      (1111111109,  "07081804", "68084774", "25091201"),
      (1111111111,  "14050471", "67062674", "99943326"),
      (1234567890,  "89005924", "91819424", "93441116"),
      (2000000000,  "69279037", "90698825", "38618901"),
      (20000000000, "65353130", "77737706", "47863826") ]
  let defaultCfg : Totp.Config := {}
  let maxCfg : Totp.Config :=
    { digits := 8, window := 10, digits_max := by decide, window_max := by decide }
  let baseStep := 1000
  let baseTime := baseStep * 30 + 15
  let codeMinus2 := Totp.codeForStep defaultCfg secretSha1 (baseStep - 2)
  let codeMinus1 := Totp.codeForStep defaultCfg secretSha1 (baseStep - 1)
  let codeNow    := Totp.codeForStep defaultCfg secretSha1 baseStep
  let codePlus1  := Totp.codeForStep defaultCfg secretSha1 (baseStep + 1)
  let codePlus2  := Totp.codeForStep defaultCfg secretSha1 (baseStep + 2)
  let codeMaxLo  := Totp.codeForStep maxCfg secretSha1 (baseStep - 10)
  let codeMaxHi  := Totp.codeForStep maxCfg secretSha1 (baseStep + 10)
  let codeMaxOutLo := Totp.codeForStep maxCfg secretSha1 (baseStep - 11)
  let codeMaxOutHi := Totp.codeForStep maxCfg secretSha1 (baseStep + 11)
  [ ("totp: RFC 6238 Appendix B SHA-1 test vectors (6/6)",
      rfcVectors.all fun (t, exp1, _, _) => Totp.codeAt cfg1 secretSha1 t == exp1),
    ("totp: RFC 6238 Appendix B SHA-256 test vectors (6/6)",
      rfcVectors.all fun (t, _, exp256, _) => Totp.codeAt cfg256 secretSha256 t == exp256),
    ("totp: RFC 6238 Appendix B SHA-512 test vectors (6/6)",
      rfcVectors.all fun (t, _, _, exp512) => Totp.codeAt cfg512 secretSha512 t == exp512),
    ("totp: verify accepts codes at -window, 0, +window and rejects at -(window+1) and +(window+1)",
      Totp.verify defaultCfg secretSha1 baseTime codeMinus1 == some (baseStep - 1)
        && Totp.verify defaultCfg secretSha1 baseTime codeNow == some baseStep
        && Totp.verify defaultCfg secretSha1 baseTime codePlus1 == some (baseStep + 1)
        && Totp.verify defaultCfg secretSha1 baseTime codeMinus2 == none
        && Totp.verify defaultCfg secretSha1 baseTime codePlus2 == none
        && Totp.verify defaultCfg secretSha1 baseTime "000000" == none),
    ("totp: Config bounds digits_max (8) and window_max (10) accept at boundary and reject one past",
      codeMaxLo.length == 8 && codeMaxHi.length == 8
        && Totp.verify maxCfg secretSha1 baseTime codeMaxLo == some (baseStep - 10)
        && Totp.verify maxCfg secretSha1 baseTime codeMaxHi == some (baseStep + 10)
        && Totp.verify maxCfg secretSha1 baseTime codeMaxOutLo == none
        && Totp.verify maxCfg secretSha1 baseTime codeMaxOutHi == none),
    ("totp: replay guard rejects same and earlier steps once lastUsedStep is recorded, accepts next",
      Totp.verify defaultCfg secretSha1 baseTime codeNow (some baseStep) == none
        && Totp.verify defaultCfg secretSha1 baseTime codeMinus1 (some baseStep) == none
        && Totp.verify defaultCfg secretSha1 baseTime codePlus1 (some baseStep) == some (baseStep + 1)),
    ("totp: Base32 secret round-trip (unpadded and padded)",
      Totp.decodeSecret (Totp.encodeSecret secretSha1) == some secretSha1
        && Totp.decodeSecret (Base32.encode .std secretSha1) == some secretSha1) ]

def schemeTests : List (String × Bool) :=
  let cookie := sealedSession true
  let cScheme : AuthScheme AuthTestDb String String :=
    Auth.cookieScheme cookie keys "https://example.test" id (fun _ u => u) (.pure some)
  let made := cookie.make keys 100 60 "ada"
  let cReq : Request :=
    { method := .get, path := [], arrived_ms := 120_000,
      headers := (made.map fun c => ("cookie", s!"{c.name}={c.value}")).toList }
  let cExpReq : Request := { cReq with arrived_ms := 160_000 }
  let apiBox : Auth.Box String := ⟨{ name := "tests-bearer" }⟩
  let bScheme : AuthScheme AuthTestDb String String :=
    Auth.bearerScheme apiBox keys (fun _ u => u) (.pure some)
  let tok := apiBox.box keys 200 "bot1"
  let bReq : Request :=
    { method := .get, path := [], arrived_ms := 150_000,
      headers := (tok.map fun t => ("authorization", s!"Bearer {t}")).toList }
  let bExpReq : Request := { bReq with arrived_ms := 200_000 }
  let mountOf (name : String) (auth : AuthScheme AuthTestDb String String) :
      Mounted AuthTestDb String (Db.TxnM AuthTestDb String) :=
    SubRouter.mount ({ name, auth, endpoints := [] } :
      SubRouter AuthTestDb String (Db.TxnM AuthTestDb String) String Unit Empty Empty String)
  let both : Router AuthTestDb String (Db.TxnM AuthTestDb String) :=
    Router.of [mountOf "api" bScheme, mountOf "web" cScheme]
  let admin : SealedCookie String :=
    { box := ⟨{ name := "tests-admin" }⟩, name := "admin", secure := true, lifetime := .maxAge 60 }
  let aScheme : AuthScheme AuthTestDb String String :=
    Auth.cookieScheme admin keys "https://example.test" id (fun _ u => u) (.pure some)
  let twoReq : Request :=
    { cReq with headers := [("cookie", cookieHeader
        (((made.toList ++ (admin.make keys 100 60 "root").toList).map fun c => (c.name, c.value))))] }
  [ ("scheme: a router reads a request's session from the first sub-router whose scheme verifies a session cookie; a bearer header, an expired cookie or no cookie scheme reads none",
      both.sessionOf cReq == some "ada" && both.sessionOf bReq == none
        && both.sessionOf cExpReq == none && (Router.of [mountOf "api" bScheme]).sessionOf cReq == none),
    ("scheme: where two sub-routers' cookie schemes both find a session in one request, the router reads the first's",
      (Router.of [mountOf "web" cScheme, mountOf "admin" aScheme]).sessionOf twoReq == some "ada"
        && (Router.of [mountOf "admin" aScheme, mountOf "web" cScheme]).sessionOf twoReq == some "root"),
    ("scheme: live options under a router bind a token to the app's own sessionOf first, else the router's",
      (both.liveOptions {}).sessionOf cReq == some "ada" && (both.liveOptions {}).sessionOf bReq == none
        && (both.liveOptions { sessionOf := fun _ => some "app" }).sessionOf cReq == some "app"),
    ("scheme: cookieScheme extracts sealed cookie, sets .cookie source and CSRF token, rejects expired",
      match cScheme.authenticate cReq with
      | some a =>
        a.user == "ada" && a.source == .cookie "ada" && Auth.checkForm keys "ada" a.csrfToken
          && (cScheme.authenticate cExpReq).isNone
      | none => false),
    ("scheme: bearerScheme extracts Authorization Bearer box, sets .header source, rejects expired",
      match bScheme.authenticate bReq with
      | some a =>
        a.user == "bot1" && a.source == .header && (bScheme.authenticate bExpReq).isNone
      | none => false) ]

def tests : List (String × Bool) :=
  sealedTests ++ cookieTests ++ tokenTests ++ loginTests ++ hashTests ++ rowTests ++ holderTests
    ++ singleUseTokenTests ++ totpTests ++ schemeTests

end LanesTests.Auth
