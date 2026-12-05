/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-! Cookies, signed tokens, password digests, failed attempts and sessions. -/

namespace LanesTests.Auth

open Lanes Lanes.Auth Lanes.Http

def key : Hmac.Key := .of "a key for tests".toUTF8

def other : Hmac.Key := .of "another key".toUTF8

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
    ("origin: a request from another site or with duplicate headers is refused, one from here or a program passes",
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
        && (post []).sameOrigin "http://127.0.0.1:8080") ]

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
        && unbox? keys p 1999 t1 "a\x00b" == none) ]

def password : Password := { cost := { ops := 1, mem_kib := 64 }, pepper := "pepper".toUTF8 }

def loginTests : List (String × Bool) :=
  let alice? := password.digest "alice" "correct horse"
  let started := (({} : Sessions).start 2 1).1
  let (twice, _) := started.start 2 2
  let (thrice, closed) := twice.start 2 3
  [ ("password: a digest depends on the password and on the user",
      alice?.isSome && alice? == password.digest "alice" "correct horse"
        && alice? != password.digest "alice" "correct horsf"
        && alice? != password.digest "bob" "correct horse"),
    ("password: and on the deployment's pepper",
      alice? != ({ password with pepper := "other".toUTF8 }).digest "alice" "correct horse"),
    ("password: a digest is 32 bytes, and reads back from its hex",
      alice?.any (fun alice => alice.bytes.size == 32 && Digest.ofHex? alice.hex == some alice)
        && Digest.ofHex? "zz" == none),
    ("attempts: the limit-th failure locks, and success does not unlock",
      let a := ((({} : Attempts).fail 3).fail 3)
      !a.locked && (a.fail 3).locked && (a.fail 3).succeed.locked && ((a.fail 3).fail 3).failures == 3),
    ("sessions: a third session closes the oldest of two",
      thrice.ids == [3, 2] && closed == [1] && thrice.live 2 && !thrice.live 1),
    ("sessions: a closed session is not live", !(thrice.close 3).live 3),
    ("sessions: with an idle lifetime, a session lets in until it has been idle that long",
      let life : Lifetime := { idle_s := some 60 }
      let s := (({} : Sessions).start 4 1 1000 life).1
      s.accepts life 1 1059 && !s.accepts life 1 1060 && !s.accepts life 2 1000
        && (s.touch life 1 1050).accepts life 1 1100 && !(s.touch life 1 1060).accepts life 1 1060),
    ("sessions: an absolute lifetime ends a session however recently it was used",
      let life : Lifetime := { idle_s := some 60, absolute_s := some 100 }
      let s := (((({} : Sessions).start 4 1 1000 life).1.touch life 1 1050).touch life 1 1090)
      s.accepts life 1 1099 && !s.accepts life 1 1100),
    ("sessions: a session over is swept by the next write, and a clock stepped back does not revive it",
      let life : Lifetime := { idle_s := some 60 }
      let s := (({} : Sessions).start 4 1 1000 life).1
      let (later, closed) := s.start 4 2 1100 life
      later.ids == [2] && closed == [1] && !later.accepts life 1 1000
        && !((s.sweep life 1100).1.accepts life 1 1000)
        && ((s.sweep life 1100).1.accepts life 2 1000 == false)),
    ("sessions: without a lifetime, none is ever over",
      let s := (({} : Sessions).start 4 1 1000).1
      s.accepts {} 1 (1000 + 10 ^ 9) && (s.sweep {} (10 ^ 9)).2.isEmpty),
    ("password: a digest prints as its first eight hex digits only, and hashes as its bytes",
      alice?.any (fun alice => reprStr alice == "<digest " ++ String.ofList (alice.hex.toList.take 8) ++ ">")
        && hash alice? == hash (password.digest "alice" "correct horse")) ]

def salt16 (b : UInt8) : {s : ByteArray // s.size = 16} :=
  ⟨⟨(List.replicate 16 b).toArray⟩, by simp [ByteArray.size]⟩

def hashTests : List (String × Bool) :=
  let stored? := (password.hash (salt16 7).1 (salt16 7).2 "correct horse").map Stored.phc
  let raised : Password := { password with cost := { ops := 2, mem_kib := 64 } }
  let repeppered : Password := { password with pepper := "another pepper".toUTF8 }
  let legacy? := (password.digest "alice" "correct horse").map Stored.raw
  [ ("password: a hash verifies its password, and no other",
      stored?.any fun stored =>
        password.verify "alice" "correct horse" stored == .ok
          && password.verify "alice" "correct horsf" stored == .wrong),
    ("password: it is a PHC string of its cost and salt, which reads back",
      stored?.any fun stored =>
        stored.text.startsWith "$argon2id$v=19$m=64,t=1,p=1$BwcHBwcHBwcHBwcHBwcHBw$"
          && Stored.read? stored.text == some stored),
    ("password: after the cost is raised, it still verifies, and asks to be hashed again",
      stored?.any fun stored =>
        raised.verify "alice" "correct horse" stored == .rehash
          && raised.verify "alice" "wrong" stored == .wrong),
    ("password: changing the pepper rejects a PHC hash made with another pepper",
      stored?.any fun stored => repeppered.verify "alice" "correct horse" stored == .wrong),
    ("password: with empty pepper, a PHC hash matches unpeppered Argon2id verification",
      let plain : Password := { password with pepper := .empty }
      (plain.hash (salt16 7).1 (salt16 7).2 "correct horse").any fun phc =>
        phc.check "correct horse".toUTF8 && plain.verify "alice" "correct horse" (.phc phc) == .ok
          && password.verify "alice" "correct horse" (.phc phc) == .wrong),
    ("password: a digest stored before verifies under its cost and pepper, and asks to be hashed again",
      legacy?.any fun legacy =>
        password.verify "alice" "correct horse" legacy == .rehash
          && password.verify "alice" "correct horsf" legacy == .wrong
          && password.verify "bob" "correct horse" legacy == .wrong
          && repeppered.verify "alice" "correct horse" legacy == .wrong),
    ("password: a digest reads back as a digest, and a PHC string as a hash",
      legacy?.any (fun legacy => Stored.read? legacy.text == some legacy && legacy.text.length == 64)
        && stored?.any (fun stored => match Stored.read? stored.text with | some (.phc _) => true | _ => false)),
    ("password: a stored value that is neither does not read",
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
        match stored with | .phc p => reprStr p == "<argon2id m=64,t=1,p=1>" | .raw _ => false),
    ("password: two hashes of one password under two salts differ",
      stored?.isSome && stored? != (password.hash (salt16 8).1 (salt16 8).2 "correct horse").map Stored.phc),
    ("secret: constant-time equality agrees with value equality",
      (⟨"abc"⟩ : Secret) == ⟨"abc"⟩ && (⟨"abc"⟩ : Secret) != ⟨"abd"⟩
        && (⟨"abc"⟩ : Secret) != ⟨"ab"⟩) ]

/-- A session's holder, which a live route reads, answers as `accepts` does on the same rows. -/
def holderTests : List (String × Bool) :=
  let scfg : Rows.Sessions.Config := { idle_s := 10, absolute_s := 100, touch_s := 3 }
  let start : Db.Db := Db.Db.empty [(Rows.Sessions.table scfg).table]
  let both (db : Db.Db) (id t : Int64) : Option (Option String × Option String) :=
    match (Rows.Sessions.holder scfg id t).run db, (Rows.Sessions.accepts scfg id t).run db with
    | .ok h, .ok (a, _) => some (h, a)
    | _, _ => none
  let cases : Except String (List (Option (Option String × Option String))) := do
    let (_, db0) ← (Rows.Sessions.open scfg 7 "ada" 0).run start
    let (_, used5) ← (Rows.Sessions.accepts scfg 7 5).run db0
    let used90 ← (List.range 10).foldlM (init := db0) fun db i =>
      (·.2) <$> (Rows.Sessions.accepts scfg 7 (Int64.ofNat ((i + 1) * 9))).run db
    let (_, closed) ← (Rows.Sessions.close scfg 7).run used5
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

/-- Failed log-ins and sessions as rows, on the store's meaning (`Lanes/Web/Auth/Rows.lean`). -/
def rowTests : List (String × Bool) :=
  let fcfg : Rows.Failures.Config := { limit := 2 }
  let scfg : Rows.Sessions.Config := { idle_s := 10, absolute_s := 100, touch_s := 3 }
  let start : Db.Db := Db.Db.empty [(Rows.Failures.table fcfg).table, (Rows.Sessions.table scfg).table]
  let failures := (do
    let a ← Rows.Failures.failed fcfg "ada"
    let b ← Rows.Failures.failed fcfg "ada"
    let other ← Rows.Failures.locked fcfg "bob"
    Rows.Failures.succeeded fcfg "ada"
    let still ← Rows.Failures.locked fcfg "ada"
    Rows.Failures.unlock fcfg "ada"
    let after ← Rows.Failures.locked fcfg "ada"
    pure (a.locked, b.locked, other, still, after)).run start
  let sessions := (do
    let opened ← Rows.Sessions.open scfg 7 "ada" 0
    let again ← Rows.Sessions.open scfg 7 "eve" 0
    let used ← Rows.Sessions.accepts scfg 7 5
    let idle ← Rows.Sessions.accepts scfg 7 30
    let _ ← Rows.Sessions.open scfg 8 "ada" 30
    Rows.Sessions.close scfg 8
    let closed ← Rows.Sessions.accepts scfg 8 31
    pure (opened, again, used, idle, closed)).run start
  let touched : Except String (Bool × Option String × Option String × Option String × Option String
      × Option Int64) := do
    let (_, db0) ← (Rows.Sessions.open scfg 7 "ada" 0).run start
    let (near, db1) ← (Rows.Sessions.accepts scfg 7 3).run db0
    let ((far, close, used, over), _) ← (do
      let far ← Rows.Sessions.accepts scfg 7 5
      let close ← Rows.Sessions.accepts scfg 7 7
      let row ← (Rows.Sessions.table scfg).get [.int 7]
      let over ← Rows.Sessions.accepts scfg 7 15
      pure (far, close, row.map Rows.SessionRow.used_s, over)).run db1
    return (decide (db1 = db0), near, far, close, over, used)
  let over : Except String (Option String × Option String × Option String × Option String
      × Option String) := do
    let (_, db0) ← (Rows.Sessions.open scfg 7 "ada" 0).run start
    let (_, used5) ← (Rows.Sessions.accepts scfg 7 5).run db0
    let (before, _) ← (Rows.Sessions.accepts scfg 7 14).run used5
    let (at15, db1) ← (Rows.Sessions.accepts scfg 7 15).run used5
    let ((again, lagging, noTime), _) ← (do
      let again ← Rows.Sessions.accepts scfg 7 14
      let lagging ← Rows.Sessions.accepts scfg 7 6
      let noTime ← Rows.Sessions.accepts scfg 7 0
      pure (again, lagging, noTime)).run db1
    return (before, at15, again, lagging, noTime)
  let absolute : Except String (Option String × Option String × Option String) := do
    let (_, db0) ← (Rows.Sessions.open scfg 7 "ada" 0).run start
    let used90 ← (List.range 10).foldlM (init := db0) fun db i =>
      (·.2) <$> (Rows.Sessions.accepts scfg 7 (Int64.ofNat ((i + 1) * 9))).run db
    let (before, _) ← (Rows.Sessions.accepts scfg 7 99).run used90
    let (at100, db1) ← (Rows.Sessions.accepts scfg 7 100).run used90
    let (again, _) ← (Rows.Sessions.accepts scfg 7 99).run db1
    return (before, at100, again)
  let times : List Int64 := [0, 6, 31, 1000]
  let framed : Except String (List (Option String) × List (Option String) × Option String) := do
    let (_, refused) ← (do
      let _ ← Rows.Sessions.open scfg 7 "ada" 0
      let _ ← Rows.Sessions.open scfg 8 "ada" 0
      let _ ← Rows.Sessions.accepts scfg 7 30
      Rows.Sessions.close scfg 8).run start
    let (_, later) ← (do
      let _ ← Rows.Failures.failed fcfg "ada"
      let _ ← Rows.Sessions.open scfg 9 "ada" 31
      let _ ← Rows.Sessions.accepts scfg 9 35
      let _ ← Rows.Sessions.accepts scfg 7 31
      Rows.Sessions.close scfg 9).run refused
    let over ← times.mapM fun t => (·.1) <$> (Rows.Sessions.accepts scfg 7 t).run later
    let closed ← times.mapM fun t => (·.1) <$> (Rows.Sessions.accepts scfg 8 t).run later
    let (opened, _) ← (do
      let _ ← Rows.Sessions.open scfg 7 "eve" 40
      Rows.Sessions.accepts scfg 7 41).run later
    return (over, closed, opened)
  let lockFramed := (do
    Rows.Failures.unlock fcfg "ada"
    let a ← Rows.Failures.failed fcfg "ada"
    let _ ← Rows.Failures.failed fcfg "bob"
    let _ ← Rows.Sessions.open scfg 7 "ada" 0
    Rows.Failures.succeeded fcfg "bob"
    Rows.Failures.unlock fcfg "bob"
    let b ← Rows.Failures.failed fcfg "ada"
    let _ ← Rows.Failures.failed fcfg "bob"
    Rows.Sessions.close scfg 7
    let still ← Rows.Failures.locked fcfg "ada"
    let bob ← Rows.Failures.locked fcfg "bob"
    pure (a.locked, b.locked, still, bob)).run start
  let lifetime (cfg : Rows.Sessions.Config) (opened_s now_s : Int64) : Except String (Option String × Bool) := do
    let start : Db.Db := Db.Db.empty [(Rows.Sessions.table cfg).table]
    let (_, db0) ← (Rows.Sessions.open cfg 7 "ada" opened_s).run start
    let (a, db1) ← (Rows.Sessions.accepts cfg 7 now_s).run db0
    return (a, decide (db1 = db0))
  let last : Int64 := Int64.ofNat (2 ^ 63 - 1)
  [ ("auth rows: a session refused as over, and one closed, are refused at every time after transactions on other rows; opened again, the id is let in",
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
        let (_, dbEmpty) ← (Rows.Failures.succeeded fcfg "ada").run start
        let (_, dbOne) ← (Rows.Failures.failed fcfg "ada").run start
        let (_, dbReset) ← (Rows.Failures.succeeded fcfg "ada").run dbOne
        let (_, dbZero) ← (Rows.Failures.succeeded fcfg "ada").run dbReset
        let (a, _) ← (Rows.Failures.read fcfg "ada").run dbZero
        return (decide (dbEmpty = start), decide (dbReset ≠ dbOne), decide (dbZero = dbReset), a.failures)
      match check with
      | .ok (true, true, true, 0) => true
      | _ => false),
    ("auth rows: Failures and Sessions tables name their account column `account`, not SQL reserved `user`",
      (Rows.Failures.table fcfg).table.columns.map (·.name) == ["account", "failures", "locked"]
        && (Rows.Sessions.table scfg).table.columns.map (·.name) == ["id", "account", "started_s", "used_s"]) ]

def tests : List (String × Bool) :=
  cookieTests ++ tokenTests ++ loginTests ++ hashTests ++ rowTests ++ holderTests

end LanesTests.Auth
