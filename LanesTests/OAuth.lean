/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check
import Lanes.Testing
import LanesTests.Web
import Lanes.Services.S3.Testing

/-!
Sign-in with another service (`Lanes/Web/Auth/OAuth.lean`, `Lanes/Web/IO/SignIn.lean`). The pure
decisions one by one; the edge as a machine, its tickets in the browsers' cookies and the states it
used, model-checked against two browsers, one of them an attacker's, that replay and swap
callbacks across a restart; and the whole flow end to end over HTTP, against the test kit's
provider (`Lanes/Testing/OAuth.lean`): a discovery document, which configures a provider through
`Discovery.read`, an authorization endpoint the test plays, a token endpoint that checks PKCE and
signs ID tokens with an RSA key made by `openssl`, a JWK Set, and a user API for a provider
without ID tokens. No real provider is called.
-/

namespace LanesTests.OAuth

open Lanes Lanes.OAuth Lanes.Http Std Std.Async
open Lanes.Testing (queryOf)

def key : Hmac.Key := .of "the edge's key, thirty-two bytes or more of it".toUTF8

def stateOf (n : Nat) : ByteArray := ByteArray.mk (Array.replicate 32 (UInt8.ofNat n))

def oidc : Provider :=
  { name := "id", authorize := "https://id.example/authorize", token := "https://id.example/token",
    scopes := ["openid", "email"], source := .idToken ["https://id.example"] "https://id.example/jwks" }

def plain : Provider :=
  { oidc with name := "plain", source := .userApi [] fun _ => .error "none" }

def client : Client :=
  { id := "app", secret := ⟨"s3cret"⟩, redirect := "https://app.example/sign-in/id/callback" }

def settings : Settings := {}

lanes_data structure OAuthDummyRow where
  id : Int64
  deriving DecidableEq, Repr, Hashable
  table oauth_dummy key id

lanes_data schema OAuthDummyDb where
  dummy : oauth_dummy
  oauthStates : (Auth.Rows.OAuthStates.tableCodec {})
  oauthTokens : (Auth.Rows.OAuthTokens.tableCodec {})

lanes_data inductive OAuthCmd : Type → Type where
  | claimState (state : String) (expires_ms : Int64) : OAuthCmd Bool
  deriving CmdKind

def oauthCmdHandler : Db.CmdHandler OAuthDummyDb String OAuthCmd where
  run
    | .claimState state expires_ms =>
      Auth.Rows.OAuthStates.claim OAuthDummyDb.oauthStatesRef state expires_ms

def runStateTxn {α : Type} (db : OAuthDummyDb) (tx : Db.TxnM OAuthDummyDb String α) :
    Option (α × OAuthDummyDb) :=
  match tx.run { now_ms := 0, seed := 0 } (fun n => Int64.ofNat n) 0 db with
  | .ok (a, db', _) => some (a, db')
  | .error _ => none

def claimStatePure (db : OAuthDummyDb) (state : String) (expires_ms : Int64) :
    Bool × OAuthDummyDb :=
  (runStateTxn db (Auth.Rows.OAuthStates.claim OAuthDummyDb.oauthStatesRef state expires_ms)).getD
    (false, db)

def get (q : List (String × String)) (name : String) : Option String :=
  (q.find? (·.1 == name)).map (·.2)

def refusal (r : Except OAuth.Refusal α) : Option OAuth.Refusal :=
  match r with
  | .error why => some why
  | .ok _ => none

def ticketOf (n now_ms : Nat) (provider : String := "id") : Ticket :=
  { provider, state := b64 (stateOf n), expires_ms := now_ms + settings.ttl_ms }

def claims : IdToken.Claims :=
  { iss := "https://id.example", sub := "u1", aud := ["app"], azp := some "app", exp := 2000,
    nonce := some "n", email := some "u@example.com", emailVerified := true }

def expect : IdToken.Expect :=
  { issuers := ["https://id.example"], clientId := "app", nonce := "n", now_s := 1000, skew_s := 60 }

def checked (c : IdToken.Claims) (x : IdToken.Expect := expect) : Option IdToken.Refusal :=
  match IdToken.check x c with
  | .ok _ => none
  | .error why => some why

def readClaims (json : String) : Option IdToken.Claims := IdToken.Claims.read json.toUTF8

def flowTests : List (String × Bool) :=
  let (url, cookie) := (begin settings key oidc client 1000 (stateOf 0)).getD ("", "")
  let q := queryOf url
  let state := (get q "state").getD ""
  let t := ticketOf 0 1000
  let g := t.grant key
  let verifier := g.verifier.reveal
  let accepts (r : Except OAuth.Refusal Ticket) := r.toOption == some t
  [ ("oauth: the S256 challenge of RFC 7636 appendix B",
      challenge "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk"
        == "E9Melhoa2OwvFrEMTJguCHaoeK1t8URWbuGJSstw-cM"),
    ("oauth: the authorization URL asks for a code, with the state, the S256 challenge and a nonce",
      url.startsWith "https://id.example/authorize?" && get q "response_type" == some "code"
        && get q "client_id" == some "app" && get q "redirect_uri" == some client.redirect
        && get q "scope" == some "openid email" && state == b64 (stateOf 0)
        && get q "code_challenge" == some (challenge verifier)
        && get q "code_challenge_method" == some "S256" && get q "nonce" == some g.nonce
        && state.length == 43 && verifier.length == 43 && g.nonce.length == 43),
    ("oauth: the cookie holds the ticket sealed under the server's key, and neither the nonce nor the verifier",
      let until_s := t.expires_ms / 1000 + 3600
      Ticket.ofCookie key 0 cookie == some t && Ticket.ofCookie (.of "another key, thirty-two bytes or more of it".toUTF8) 0 cookie == none
        && Ticket.ofCookie key (t.expires_ms + 3600 * 1000) cookie == none
        && cookie.startsWith s!"v2.0.{until_s}."
        && (cookie.splitOn verifier).length == 1 && (cookie.splitOn g.nonce).length == 1
        && (cookie.splitOn state).length == 1
        && Ticket.ofCookie key 0 (cookie.replace s!".{until_s}." s!".{until_s + 1}.") == none
        && ((ticketOf 1 5 "a.b").toCookie key).bind (Ticket.ofCookie key 0) == some (ticketOf 1 5 "a.b")
        && (ticketOf 1 5).grant key != g),
    ("oauth: a sign-in whose cookie would pass Auth.box_max bytes is not begun, and a long one under it is",
      (begin settings key { oidc with name := String.ofList (List.replicate 4000 'p') } client 1000
        (stateOf 0)).isNone
        && (begin settings key { oidc with name := String.ofList (List.replicate 2500 'p') } client 1000
          (stateOf 0)).isSome),
    ("oauth: OAuth 2.0 alone is asked for no nonce, and extra parameters are added",
      let (url, _) := (begin settings key { plain with extra := [("prompt", "consent")] } client
        1000 (stateOf 0)).getD ("", "")
      (get (queryOf url) "nonce").isNone && get (queryOf url) "prompt" == some "consent"),
    ("oauth: a callback with its browser's ticket, on its provider's route, before it expires, is accepted",
      accepts (check key 2000 "id" (some cookie) state)),
    ("oauth: a browser without a ticket of the server's is refused",
      refusal (check key 2000 "id" none state) == some .unknownState
        && refusal (check key 2000 "id" (some "forged") state) == some .unknownState
        && refusal (check (.of "another key, thirty-two bytes or more of it".toUTF8) 2000 "id" (some cookie) state)
          == some .unknownState),
    ("oauth: a state that is not its browser's ticket's is refused: another browser's, or none issued",
      let (_, other) := (begin settings key oidc client 1000 (stateOf 1)).getD ("", "")
      refusal (check key 2000 "id" (some other) state) == some .otherBrowser
        && refusal (check key 2000 "id" (some cookie) "forged") == some .otherBrowser),
    ("oauth: on another provider's route the state is refused",
      refusal (check key 2000 "plain" (some cookie) state) == some .otherProvider),
    ("oauth: a callback once the sign-in has expired is refused",
      refusal (check key (1000 + settings.ttl_ms) "id" (some cookie) state) == some .expired
        && accepts (check key (999 + settings.ttl_ms) "id" (some cookie) state)),
    ("oauth: OAuthStates.claim claims a state once and refuses every subsequent claim",
      let (ok1, db1) := claimStatePure OAuthDummyDb.empty t.state (Int64.ofNat t.expires_ms)
      let (ok2, db2) := claimStatePure db1 t.state (Int64.ofNat t.expires_ms)
      ok1 && !ok2 && db2 == db1),
    ("oauth: beginnings keep nothing: after 1024 other states claimed, a victim's sign-in is accepted",
      let dbAfter := (List.range 1024).foldl
        (fun db i => (claimStatePure db s!"other {i}" (Int64.ofNat (2000 + i))).2)
        OAuthDummyDb.empty
      dbAfter.oauthStates.size == 1024 && accepts (check key 3000 "id" (some cookie) state)
        && (claimStatePure dbAfter t.state (Int64.ofNat t.expires_ms)).1),
    ("oauth: OAuthStates.pruneBefore deletes expired states and keeps unexpired states",
      let (_, db1) := claimStatePure OAuthDummyDb.empty "s1" 10
      let (_, db2) := claimStatePure db1 "s2" 20
      let (_, db3) := claimStatePure db2 "s3" 30
      match runStateTxn db3 (Auth.Rows.OAuthStates.pruneBefore OAuthDummyDb.oauthStatesRef 20) with
      | some (pruned, db4) =>
        pruned == 1 && !db4.oauthStates.contains "s1"
          && db4.oauthStates.contains "s2" && db4.oauthStates.contains "s3"
          && !(claimStatePure db4 "s2" 20).1 && !(claimStatePure db4 "s3" 30).1
      | none => false),
    ("oauth: over a run of claims, a state is accepted once however often its ticket comes",
      let runClaims (ops : List Ticket) : List String :=
        (ops.foldl (fun (db, acc) tk =>
          let (ok, db') := claimStatePure db tk.state (Int64.ofNat tk.expires_ms)
          (db', if ok then acc ++ [tk.state] else acc)) (OAuthDummyDb.empty, [])).2
      runClaims [t, t, ticketOf 1 0, t] == [t.state, (ticketOf 1 0).state]),
    ("oauth: the provider's answer is a code and the state, or an error, with optional RFC 9207 iss",
      (match Answer.read [("state", "s"), ("code", "c")] with
        | .code c s iss => c == ⟨"c"⟩ && s == "s" && iss == none | _ => false)
      && (match Answer.read [("state", "s"), ("code", "c"), ("iss", "https://id.example")] with
        | .code c s iss => c == ⟨"c"⟩ && s == "s" && iss == some "https://id.example" | _ => false)
      && (match Answer.read [("error", "access_denied"), ("state", "s"), ("iss", "https://id.example")] with
        | .error e s iss => e == "access_denied" && s == some "s" && iss == some "https://id.example" | _ => false)
      && (Answer.read [("state", "s"), ("code", "c"), ("iss", "a"), ("iss", "b")] matches .malformed)
      && (Answer.read [("code", "c")] matches .malformed)
      && (Answer.read [] matches .malformed)),
    ("oauth: a discovery document gives a provider of OpenID Connect, respecting RFC 9207 metadata and userinfo_endpoint",
      let doc := "{\"issuer\":\"https://id.example\",\"authorization_endpoint\":\"https://id.example/a\",\
        \"token_endpoint\":\"https://id.example/t\",\"jwks_uri\":\"https://id.example/k\",\
        \"userinfo_endpoint\":\"https://id.example/u\",\
        \"id_token_signing_alg_values_supported\":[\"RS256\",\"ES256\"],\
        \"code_challenge_methods_supported\":[\"S256\"]}"
      let docNoUi := "{\"issuer\":\"https://id.example\",\"authorization_endpoint\":\"https://id.example/a\",\
        \"token_endpoint\":\"https://id.example/t\",\"jwks_uri\":\"https://id.example/k\"}"
      let doc9207 := doc.replace "}" ",\"authorization_response_iss_parameter_supported\":true}"
      let docHttp := doc.replace "https://id.example/u" "http://id.example/u"
      Discovery.url "https://id.example" == "https://id.example/.well-known/openid-configuration"
        && Discovery.url "https://id.example/" == "https://id.example/.well-known/openid-configuration"
        && Discovery.url "https://id.example/tenant" == "https://id.example/tenant/.well-known/openid-configuration"
        && (match Discovery.read doc with
          | some d =>
            d.algs == ["RS256", "ES256"] && d.challenges == ["S256"] && !d.issuerParamSupported
              && d.userinfo == some "https://id.example/u"
              && (match d.provider "id" with
                | .ok p =>
                  p.authorize == "https://id.example/a" && p.token == "https://id.example/t"
                    && p.userinfo == none
                    && p.issuerCheck == .ifPresent ["https://id.example"]
                    && (match p.source with
                      | .idToken issuers jwks => issuers == ["https://id.example"] && jwks == "https://id.example/k"
                      | .userApi .. => false)
                | .error _ => false)
              && (match d.provider "id" (userInfo := .ignore) with
                | .ok pIgn => pIgn.userinfo == none
                | .error _ => false)
              && (match d.provider "id" (userInfo := .ifAdvertised) with
                | .ok pAdv => pAdv.userinfo == some "https://id.example/u"
                | .error _ => false)
              && (match d.provider "id" (userInfo := .required) with
                | .ok pUi => pUi.userinfo == some "https://id.example/u"
                    && pUi.called == ["https://id.example/t", "https://id.example/k", "https://id.example/u"]
                | .error _ => false)
              && (Discovery.read "{\"issuer\":\"i\"}").isNone
          | none => false)
        && (match Discovery.read docNoUi with
          | some dNoUi =>
            (dNoUi.provider "id" (userInfo := .required) matches .error .missingUserInfoEndpoint)
              && (match dNoUi.provider "id" (userInfo := .ifAdvertised) with
                | .ok pAdv => pAdv.userinfo == none
                | .error _ => false)
          | none => false)
        && (match Discovery.read doc9207 with
          | some d => d.issuerParamSupported
              && (match d.provider "id" with
                | .ok p => p.issuerCheck == .required ["https://id.example"]
                | .error _ => false)
          | none => false)
        && (Discovery.verify "https://id.example" doc true .required).toOption.isSome
        && (Discovery.verify "https://id.example" docNoUi true .required
          matches .error .missingUserInfoEndpoint)
        && (Discovery.verify "https://id.example" docNoUi true .ifAdvertised).toOption.isSome
        && (Discovery.verify "https://other.example" doc true
          matches .error (.issuerMismatch "https://other.example" "https://id.example"))
        && (Discovery.verify "https://id.example" docHttp true
          matches .error (.invalidUrl "http://id.example/u"))
        && (Discovery.verify "https://id.example" docHttp false).toOption.isSome
        && (Discovery.verify "https://id.example" "{bad" true matches .error .malformed)),
    ("oauth: UserInfo.verify enforces OIDC Core §5.3.4 sub match and UserInfo.merge preserves key and emailVerified safety",
      let id0 : Identity :=
        { issuer := "https://id.example", subject := "u1",
          email := some "u1@corp.example", emailVerified := true }
      let goodBody := "{\"sub\":\"u1\",\"name\":\" Ada <L>\\n\",\"picture\":\"https://id.example/p.png\",\"hd\":\"corp.example\"}".toUTF8
      let swapSubBody := "{\"sub\":\"u2\",\"email\":\"admin@corp.example\",\"email_verified\":true}".toUTF8
      let diffEmailBody := "{\"sub\":\"u1\",\"email\":\"other@evil.example\"}".toUTF8
      let dupSubBody := "{\"sub\":\"u1\",\"sub\":\"u2\"}".toUTF8
      (match UserInfo.verify "u1" goodBody with
        | .ok u =>
          let merged := u.merge id0
          u.sub == "u1" && merged.issuer == "https://id.example" && merged.subject == "u1"
            && merged.email == some "u1@corp.example" && merged.emailVerified == true
            && merged.name.map (·.val) == some "Ada <L>"
            && merged.picture == some "https://id.example/p.png"
            && merged.hostedDomain == some "corp.example"
        | .error _ => false)
        && (UserInfo.verify "u1" swapSubBody matches .error .subjectMismatch)
        && (UserInfo.verify "u1" dupSubBody matches .error .malformed)
        && (UserInfo.verify "u1" "{\"sub\":\"\"}".toUTF8 matches .error .malformed)
        && (match UserInfo.verify "u1" diffEmailBody with
          | .ok u =>
            let merged := u.merge id0
            merged.email == some "other@evil.example" && merged.emailVerified == false
          | .error _ => false)
        && (UserInfo.apply id0 (.ok (.text "{}" 500)) matches .error (.userInfo (.status 500)))
        && (UserInfo.apply id0 (.error .timedOut) matches .error (.userInfo (.http _)))),
    ("oauth: max_age and acr_values on Provider are sent on the authorization URL",
      let p : Provider := { oidc with maxAge_s := some 300, allowedAcrs := ["urn:mfa", "urn:hw"] }
      let (u, _) := (begin settings key p client 1000 (stateOf 0)).getD ("", "")
      let q' := queryOf u
      get q' "max_age" == some "300" && get q' "acr_values" == some "urn:mfa urn:hw"),
    ("oauth: the state of the provider's answer, an error's included",
      (Answer.read [("state", "s"), ("code", "c")]).state == some "s"
        && (Answer.read [("error", "e"), ("state", "s")]).state == some "s"
        && (Answer.read [("error", "e")]).state == none && (Answer.read []).state == none),
    ("oauth: a user API answers JSON with status 200, or the sign-in is refused",
      (userAnswer (.ok (.text "{\"id\":1}"))).toOption == some (Json.mkObj [("id", (1 : Nat))])
        && (match userAnswer (.ok (.text "{}" 401)) with
          | .error (.userApi "status 401") => true | _ => false)
        && (userAnswer (.ok (.text "not json")) matches .error (.userApi _))
        && (userAnswer (.error .timedOut) matches .error (.userApi _))),
    ("oauth: a failed JWKS fetch on an empty cache still respects minRefresh_ms to avoid retry storms",
      let (_, claimed) := Keys.claim [] settings "id" 1000 none
      let (_, afterFail) := Keys.put claimed settings "id" 1000 none
      !(Keys.claim afterFail settings "id" (1000 + settings.minRefresh_ms - 1) none).1 matches .fetch
        && (Keys.claim afterFail settings "id" (1000 + settings.minRefresh_ms) none).1 matches .fetch),
    ("oauth: a refusal is answered 403 with its reason, and no value",
      let r := refusedResponse (.denied "access_denied")
      r.status == 403 && String.fromUTF8? r.body == some "sign-in refused: the provider said access_denied\n"
        && [OAuth.Refusal.unknownProvider, .unknownState, .otherBrowser, .otherProvider, .expired,
            .used, .malformed, .issuerMismatch, .missingIssuer, .token "x", .idToken .nonce,
            .userInfo .subjectMismatch, .userInfo .malformed, .userInfo (.status 500),
            .userInfo (.http "x"), .userApi "y", .unfinished].all (!·.describe.isEmpty)),
    ("oauth: the code is exchanged with the verifier and the client's secret",
      tokenForm client ⟨"c"⟩ ⟨"v"⟩ == [("grant_type", "authorization_code"), ("code", "c"),
        ("redirect_uri", client.redirect), ("client_id", "app"), ("client_secret", "s3cret"),
        ("code_verifier", "v")]),
    ("oauth: the token endpoint's answer: a bearer token and an ID token, or its error",
      (match Tokens.read 200 "{\"access_token\":\"a\",\"token_type\":\"Bearer\",\"id_token\":\"i\"}".toUTF8 with
        | .ok t => t.access == ⟨"a"⟩ && t.idToken == some ⟨"i"⟩ | _ => false)
      && (Tokens.read 200 "{\"access_token\":\"a\",\"token_type\":\"bearer\"}".toUTF8 matches .ok _)
      && (match Tokens.read 400 "{\"error\":\"invalid_grant\"}".toUTF8 with
        | .error (.token "invalid_grant") => true | _ => false)
      && (Tokens.read 200 "{\"access_token\":\"a\",\"token_type\":\"mac\"}".toUTF8 matches .error _)
      && (Tokens.read 500 "{\"access_token\":\"a\",\"token_type\":\"Bearer\"}".toUTF8 matches .error _)
      && (Tokens.read 200 "access_token=a".toUTF8 matches .error _)
      && (tokenAnswer (.error .timedOut) matches .error (.token _))) ]

def compact (header : String) : Option Jose.Compact :=
  (Jose.Compact.read s!"{b64 header.toUTF8}.{b64 "{}".toUTF8}.{b64 "sig".toUTF8}").toOption

def callbackTests : List (String × Bool) :=
  let (url, cookie) := (begin settings key oidc client 1000 (stateOf 0)).getD ("", "")
  let (_, other) := (begin settings key oidc client 1000 (stateOf 1)).getD ("", "")
  let t := ticketOf 0 1000
  let code := [("code", "c"), ("state", t.state)]
  let denied := [("error", "access_denied"), ("state", t.state)]
  let arrived (query : List (String × String)) (cookie : Option String) (now_ms : Nat := 2000) :=
    Callback.validate key "id" client now_ms cookie query
  let validateAndClaim (db : OAuthDummyDb) (query : List (String × String))
      (cookie : Option String) (now_ms : Nat := 2000) :
      Except OAuth.Refusal Callback.Exchange × OAuthDummyDb :=
    match Callback.validate key "id" client now_ms cookie query with
    | .error why => (.error why, db)
    | .ok x =>
      let (claimed, db') := claimStatePure db x.ticket.state (Int64.ofNat x.ticket.expires_ms)
      if claimed then (.ok x, db') else (.error .used, db')
  let bearer : Response := .text "{\"access_token\":\"a\",\"token_type\":\"Bearer\"}"
  let id : Identity := { issuer := "i", subject := "s" }
  let hub : Source := .userApi ["u1", "u2"] fun _ => .ok id
  let asks (source : Source) (answered : Except Client.Failure Response) : String :=
    match Callback.exchanged source answered with
    | .ok (.keys issuers jwks token _) => s!"keys {issuers} {jwks} {token.kid}"
    | .ok (.users urls _ access) => s!"users {urls} {access.reveal}"
    | .error why => why.describe
  let idToken (header : String) : Response :=
    .text s!"\{\"access_token\":\"a\",\"token_type\":\"Bearer\",\"id_token\":\"\
      {b64 header.toUTF8}.{b64 "{}".toUTF8}.{b64 "s".toUTF8}\"}"
  [ ("oauth callback: a code with its browser's ticket is exchanged with the verifier whose challenge was sent",
      match arrived code (some cookie) with
      | .ok x => x.ticket == t && x.form == tokenForm client ⟨"c"⟩ (t.grant key).verifier
          && (get x.form "code_verifier").map challenge == get (queryOf url) "code_challenge"
      | .error _ => false),
    ("oauth callback: a provider's error is told to the browser that began the sign-in, and to no other",
      refusal (arrived denied (some cookie)) == some (.denied "access_denied")
        && refusal (arrived denied none) == some .unknownState
        && refusal (arrived denied (some other)) == some .otherBrowser
        && refusal (Callback.validate key "plain" client 2000 (some cookie) denied)
          == some .otherProvider
        && refusal (arrived denied (some cookie) t.expires_ms) == some .expired),
    ("oauth callback: an answer without a state, or without a code, is malformed",
      refusal (arrived [("error", "e")] (some cookie)) == some .malformed
        && refusal (arrived [("code", "c")] (some cookie)) == some .malformed
        && refusal (arrived [("state", t.state)] (some cookie)) == some .malformed),
    ("oauth callback: a code is exchanged until the millisecond its ticket expires, and never a state used",
      let (_, dbUsed) := claimStatePure OAuthDummyDb.empty t.state (Int64.ofNat t.expires_ms)
      (arrived code (some cookie) (t.expires_ms - 1)).toOption.isSome
        && refusal (arrived code (some cookie) t.expires_ms) == some .expired
        && refusal (validateAndClaim dbUsed code (some cookie) 2000).1 == some .used
        && refusal (arrived code none) == some .unknownState
        && refusal (arrived code (some other)) == some .otherBrowser),
    ("oauth callback: the token endpoint's answer says what is asked next, or refuses",
      asks plain.source (.error .timedOut) == "no token: no answer: no answer by the deadline"
        && asks plain.source (.ok (.text "{\"error\":\"invalid_grant\"}" 400)) == "no token: invalid_grant"
        && asks hub (.ok bearer) == "users [u1, u2] a"
        && asks oidc.source (.ok bearer) == (OAuth.Refusal.idToken (.jose .malformed)).describe
        && asks oidc.source (.ok (idToken "{")) == (OAuth.Refusal.idToken (.jose .malformed)).describe
        && asks oidc.source (.ok (idToken "{\"alg\":\"none\"}"))
          == (OAuth.Refusal.idToken (.jose (.alg "none"))).describe
        && asks oidc.source (.ok (idToken "{\"alg\":\"RS256\",\"kid\":\"k1\"}"))
          == "keys [https://id.example] https://id.example/jwks (some k1)"),
    ("oauth callback: an ID token no key of the provider signed gives no identity",
      (compact "{\"alg\":\"RS256\"}").any fun c =>
        refusal (Callback.known settings client key t 2000 ["https://id.example"] [] c)
          == some (.idToken (.jose .unknownKey))),
    ("oauth callback: the ID token is checked against the client, the ticket's nonce and the seconds now",
      let x := Callback.expect settings client key t 61999 ["i"]
      x.clientId == "app" && x.nonce == (t.grant key).nonce && x.now_s == 61 && x.skew_s == 60
        && x.issuers == ["i"] && x.nonce != ((ticketOf 1 1000).grant key).nonce),
    ("oauth callback: a user API that does not answer, or whose answers the provider's reader refuses, gives no identity",
      let user : Response := .text "{}"
      (Callback.told (fun js => if js.length == 2 then .ok id else .error "short")
          [.ok user, .ok user]).toOption == some id
        && refusal (Callback.told (fun _ => .ok id) [.ok user, .error .timedOut])
          == some (.userApi "no answer: no answer by the deadline")
        && refusal (Callback.told (fun _ => .ok id) [.ok (.text "{}" 500)])
          == some (.userApi "status 500")
        && refusal (Callback.told (fun _ => .error "short") [.ok user]) == some (.userApi "short")),
    ("oauth callback: the state is claimed until the millisecond its ticket expires, and once",
      let (first, db1) := validateAndClaim OAuthDummyDb.empty code (some cookie) (t.expires_ms - 1)
      first.toOption.isSome
        && (Callback.finish (t.expires_ms - 1) t id).toOption == some id
        && refusal (Callback.finish t.expires_ms t id) == some .expired
        && refusal (validateAndClaim db1 code (some cookie) (t.expires_ms - 1)).1 == some .used
        && refusal (validateAndClaim OAuthDummyDb.empty code (some cookie) t.expires_ms).1 == some .expired
        && (validateAndClaim OAuthDummyDb.empty code (some cookie) t.expires_ms).2.oauthStates.size == 0),
    ("oauth callback: a state refused as used stays used, so a third callback is refused too",
      let (_, db1) := validateAndClaim OAuthDummyDb.empty code (some cookie) 2000
      let (second, db2) := validateAndClaim db1 code (some cookie) 2001
      refusal second == some .used
        && refusal (validateAndClaim db2 code (some cookie) 2002).1 == some .used
        && refusal (validateAndClaim db2 code (some cookie) 2003).1 == some .used),
    ("oauth callback: the user API is asked URL by URL, and no more after an answer refused",
      let user : Response := .text "{}"
      let urls := ["u1", "u2", "u3"]
      Callback.next urls [] == some "u1" && Callback.next urls [.ok user] == some "u2"
        && Callback.next urls [.ok user, .ok user, .ok user] == none
        && Callback.next urls [.error .timedOut] == none
        && Callback.next urls [.ok user, .ok (.text "{}" 500)] == none
        && Callback.next urls [.ok user, .ok (.text "not json")] == none),
    ("oauth callback: validate and claim mark the state used before token exchange, and finish rejects expired tickets",
      let (first, db1) := validateAndClaim OAuthDummyDb.empty code (some cookie) 2000
      let (replay, _) := validateAndClaim db1 code (some cookie) 2001
      (match first with
        | .ok x => x.ticket == t && (Callback.finish (t.expires_ms - 1) x.ticket id).toOption == some id
            && refusal (Callback.finish t.expires_ms x.ticket id) == some .expired
        | .error _ => false)
        && refusal replay == some .used),
    ("oauth callback: RFC 9207 iss parameter is checked before code exchange",
      let codeWithIss (i : String) := code ++ [("iss", i)]
      let deniedWithIss (i : String) := denied ++ [("iss", i)]
      let ifPres := IssuerCheck.ifPresent ["https://id.example"]
      let req := IssuerCheck.required ["https://id.example"]
      (Callback.validate key "id" client 2000 (some cookie) code ifPres).toOption.isSome
        && (Callback.validate key "id" client 2000 (some cookie) (codeWithIss "https://id.example") ifPres).toOption.isSome
        && refusal (Callback.validate key "id" client 2000 (some cookie) (codeWithIss "https://evil.example") ifPres)
          == some .issuerMismatch
        && refusal (Callback.validate key "id" client 2000 (some cookie) code req)
          == some .missingIssuer
        && (Callback.validate key "id" client 2000 (some cookie) (codeWithIss "https://id.example") req).toOption.isSome
        && refusal (Callback.validate key "id" client 2000 (some cookie) (codeWithIss "https://evil.example") req)
          == some .issuerMismatch
        && refusal (Callback.validate key "id" client 2000 (some cookie) (deniedWithIss "https://evil.example") ifPres)
          == some .issuerMismatch
        && refusal (Callback.validate key "id" client 2000 (some cookie) denied req)
          == some .missingIssuer
        && refusal (Callback.validate key "id" client 2000 (some cookie) (deniedWithIss "https://id.example") req)
          == some (.denied "access_denied")),
    ("oauth callback: the URLs a provider is called at",
      oidc.called == ["https://id.example/token", "https://id.example/jwks"]
        && { plain with source := hub }.called == ["https://id.example/token", "u1", "u2"]) ]

def keysTests : List (String × Bool) :=
  let s : Settings := { minRefresh_ms := 100, maxAge_ms := 1000 }
  let k1 : Jose.Jwk := { kid := some "k1", key := .p256 .empty .empty }
  let held : Keys := { keys := [k1], fetched_ms := some 0, since_ms := some 0 }
  let isFetch (l : Lookup) := l matches .fetch
  [ ("oauth keys: none fetched is a fetch", isFetch (({} : Keys).lookup s 0 none)),
    ("oauth keys: fresh keys with the kid are used",
      !isFetch (held.lookup s 999 (some "k1")) && !isFetch (held.lookup s 999 none)),
    ("oauth keys: a kid not held is fetched, but not within minRefresh_ms of the last fetch",
      !isFetch (held.lookup s 99 (some "k2")) && isFetch (held.lookup s 100 (some "k2"))),
    ("oauth keys: old keys are fetched again", isFetch (held.lookup s 1000 (some "k1"))),
    ("oauth keys: a fetch that gave nothing keeps the keys held and starts the wait again",
      let after := held.fetched 500 none
      after.keys.length == 1 && after.fetched_ms == some 500 && !isFetch (after.lookup s 599 (some "k2"))),
    ("oauth keys: a fetch that gave nothing does not make old keys new: they are fetched again \
      once minRefresh_ms has passed, not used for another maxAge_ms",
      let after := held.fetched 1000 none
      after.since_ms == some 0 && !isFetch (after.lookup s 1099 (some "k1"))
        && isFetch (after.lookup s 1100 (some "k1"))
        && (held.fetched 1000 (some [k1])).since_ms == some 1000
        && !isFetch ((held.fetched 1000 (some [k1])).lookup s 1999 (some "k1"))),
    ("oauth keys: keys older than maxAge_ms check no token while they cannot be fetched again: \
      the lookup gives none, however often the fetch fails",
      let after := held.fetched 1000 none
      let none? (l : Lookup) := l matches .use []
      none? (after.lookup s 1050 (some "k1")) && none? (after.lookup s 1099 none)
        && none? (((after.fetched 1100 none).fetched 1200 none).lookup s 1250 (some "k1"))
        && !none? ((held.fetched 500 none).lookup s 550 (some "k1"))
        && (Keys.put [("id", held)] s "id" 1000 none).1.isEmpty
        && (Keys.put [("id", held)] s "id" 999 none).1.length == 1),
    ("oauth keys: of callbacks at once one fetches, and none again until minRefresh_ms after",
      let (first, all) := Keys.claim [] s "id" 0 (some "k2")
      let (keys, stored) := Keys.put all s "id" 0 (keysAnswer (.ok (.text "{\"keys\":[]}")))
      isFetch first && !isFetch (Keys.claim all s "id" 99 (some "k2")).1
        && isFetch (Keys.claim all s "id" 100 (some "k2")).1 && keys.isEmpty
        && !isFetch (Keys.claim stored s "id" 99 (some "k2")).1
        && isFetch (Keys.claim stored s "other" 0 none).1 && all.length == 1 && stored.length == 1),
    ("oauth keys: each provider's keys are claimed, fetched and kept under its own name",
      let k2 : Jose.Jwk := { kid := some "k2", key := .p256 .empty .empty }
      let both : List (String × Keys) := [("a", held), ("b", { keys := [k2], fetched_ms := some 0, since_ms := some 0 })]
      let kids (all : List (String × Keys)) (provider : String) :=
        ((all.lookup provider).getD {}).keys.map (·.kid)
      let fetchedAt (all : List (String × Keys)) (provider : String) :=
        (all.lookup provider).bind (·.fetched_ms)
      let (claimed, after) := Keys.claim both s "b" 500 (some "k9")
      let (got, put) := Keys.put after s "b" 500 none
      (match (Keys.claim both s "b" 50 (some "k2")).1 with
        | .use keys => keys.map (·.kid) == [some "k2"]
        | .fetch => false)
        && isFetch claimed && after.length == 2 && kids after "a" == [some "k1"]
        && fetchedAt after "a" == some 0 && fetchedAt after "b" == some 500
        && got.map (·.kid) == [some "k2"] && put.length == 2
        && (Keys.put both s "b" 500 none).1.map (·.kid) == [some "k2"]
        && kids put "a" == [some "k1"] && kids put "b" == [some "k2"]),
    ("oauth keys: a fetch that was not answered keeps a provider's keys",
      let all := [("id", held)]
      (Keys.put all s "id" 500 none).1.length == 1
        && (Keys.put all s "id" 500 (keysAnswer (.ok (.text "no" 500)))).1.length == 1
        && (Keys.put all s "id" 500 (keysAnswer (.ok (.text "{\"keys\":[]}")))).1.isEmpty),
    ("oauth keys: an answer that is not a JWK Set gives no keys",
      (keysAnswer (.ok (.text "{}"))).isNone && (keysAnswer (.error .timedOut)).isNone
        && (keysAnswer (.ok (.text "{\"keys\":[]}" 404))).isNone
        && (keysAnswer (.ok (.text "{\"keys\":[]}"))).any (·.isEmpty)) ]

def claimTests : List (String × Bool) :=
  [ ("id token: claims that pass every check give the identity",
      match IdToken.check expect claims with
      | .ok id => id == {
          issuer := "https://id.example", subject := "u1", email := some "u@example.com",
          emailVerified := true }
      | .error _ => false),
    ("id token: another issuer is refused", checked { claims with iss := "https://evil" } == some .issuer),
    ("id token: another audience is refused", checked { claims with aud := ["other"] } == some .audience),
    ("id token: several audiences need this client as authorized party",
      checked { claims with aud := ["app", "other"], azp := none } == some .authorizedParty
        && checked { claims with aud := ["app", "other"] } == none
        && checked { claims with azp := some "other" } == some .authorizedParty
        && checked { claims with azp := none } == none),
    ("id token: expired beyond the skew is refused, within it accepted",
      checked { claims with exp := 940 } == some .expired && checked { claims with exp := 941 } == none),
    ("id token: not valid before a time beyond the skew is refused",
      checked { claims with nbf := some 1061 } == some .notYetValid
        && checked { claims with nbf := some 1060 } == none),
    ("id token: another nonce, or none, is refused",
      checked { claims with nonce := some "m" } == some .nonce
        && checked { claims with nonce := none } == some .nonce),
    ("id token: the claims are read with their types",
      readClaims "{\"iss\":\"i\",\"sub\":\"s\",\"aud\":\"a\",\"exp\":5}"
          == some { iss := "i", sub := "s", aud := ["a"], exp := 5 }
        && (readClaims "{\"iss\":\"i\",\"sub\":\"s\",\"aud\":[\"a\",\"b\"],\"exp\":5,\"nonce\":\"n\",\
            \"email\":\"e\",\"email_verified\":true}").any (·.aud == ["a", "b"])),
    ("id token: the hosted domain `hd` is read into the identity, and is none when absent",
      (readClaims "{\"iss\":\"i\",\"sub\":\"s\",\"aud\":\"a\",\"exp\":5,\"hd\":\"example.com\"}").any
          (·.identity.hostedDomain == some "example.com")
        && (readClaims "{\"iss\":\"i\",\"sub\":\"s\",\"aud\":\"a\",\"exp\":5}").any
          (·.identity.hostedDomain.isNone)
        && (readClaims "{\"iss\":\"i\",\"sub\":\"s\",\"aud\":\"a\",\"exp\":5,\"hd\":7}").isNone),
    ("id token: claims of other types, a fractional time or an empty subject are refused",
      [ "{\"iss\":\"i\",\"sub\":\"\",\"aud\":\"a\",\"exp\":5}",
        "{\"iss\":\"i\",\"sub\":\"s\",\"aud\":\"a\",\"exp\":5.5}",
        "{\"iss\":\"i\",\"sub\":\"s\",\"aud\":[1],\"exp\":5}",
        "{\"iss\":\"i\",\"sub\":\"s\",\"aud\":\"a\",\"exp\":\"5\"}",
        "{\"iss\":\"i\",\"sub\":\"s\",\"aud\":\"a\",\"exp\":5,\"email_verified\":\"true\"}",
        "{\"iss\":\"i\",\"sub\":\"s\",\"aud\":\"a\",\"exp\":5,\"nonce\":1}",
        "{\"iss\":\"i\",\"sub\":\"s\",\"aud\":\"a\",\"exp\":5,\"name\":7}",
        "{\"sub\":\"s\",\"aud\":\"a\",\"exp\":5}", "[]", "" ].all (readClaims · |>.isNone)),
    ("id token: the name is read, and the identity's is cleaned and bounded, or none",
      let named (n : String) := (readClaims s!"\{\"iss\":\"i\",\"sub\":\"s\",\"aud\":\"a\",\"exp\":5,\
        \"name\":{Json.renderString n}}").bind fun c => c.identity.name.map (·.val)
      named "Ada <Lovelace>" == some "Ada <Lovelace>" && named " a\x00b\u202Ec\n" == some "abc"
        && named (String.ofList (List.replicate 200 'n')) == some (String.ofList (List.replicate 64 'n'))
        && named "\x01 " == none
        && (readClaims "{\"iss\":\"i\",\"sub\":\"s\",\"aud\":\"a\",\"exp\":5}").any
          (·.identity.name.isNone)),
    ("id token: iat in the future beyond skew is refused, within skew accepted, non-integer malformed",
      checked { claims with iat := some 1000 } == none
        && checked { claims with iat := some 1060 } == none
        && checked { claims with iat := some 1061 } == some .issuedInFuture
        && (readClaims "{\"iss\":\"i\",\"sub\":\"s\",\"aud\":\"a\",\"exp\":5,\"iat\":10}").any
          (·.iat == some 10)
        && (readClaims "{\"iss\":\"i\",\"sub\":\"s\",\"aud\":\"a\",\"exp\":5,\"iat\":\"10\"}").isNone
        && (readClaims "{\"iss\":\"i\",\"sub\":\"s\",\"aud\":\"a\",\"exp\":5,\"iat\":10.5}").isNone),
    ("id token: auth_time is checked against maxAge_s + skew and rejected if in the future",
      let xAge : IdToken.Expect := { expect with maxAge_s := some 300 }
      checked { claims with authTime := some 1060 } == none
        && checked { claims with authTime := some 1061 } == some .authTime
        && checked claims xAge == some .authTime
        && checked { claims with authTime := some 640 } xAge == none
        && checked { claims with authTime := some 639 } xAge == some .authTime
        && checked { claims with authTime := some 1061 } xAge == some .authTime
        && (readClaims "{\"iss\":\"i\",\"sub\":\"s\",\"aud\":\"a\",\"exp\":5,\"auth_time\":900}").any
          (fun c => c.authTime == some 900 && c.identity.authTime == some 900)
        && (readClaims "{\"iss\":\"i\",\"sub\":\"s\",\"aud\":\"a\",\"exp\":5,\"auth_time\":\"900\"}").isNone),
    ("id token: acr is checked against allowedAcrs when configured and exposed on Identity",
      let xAcr : IdToken.Expect := { expect with allowedAcrs := ["urn:mfa", "urn:hw"] }
      checked { claims with acr := some "urn:pw" } == none
        && checked claims xAcr == some .acr
        && checked { claims with acr := some "urn:pw" } xAcr == some .acr
        && checked { claims with acr := some "urn:mfa" } xAcr == none
        && (readClaims "{\"iss\":\"i\",\"sub\":\"s\",\"aud\":\"a\",\"exp\":5,\"acr\":\"urn:mfa\"}").any
          (fun c => c.acr == some "urn:mfa" && c.identity.acr == some "urn:mfa")
        && (readClaims "{\"iss\":\"i\",\"sub\":\"s\",\"aud\":\"a\",\"exp\":5,\"acr\":1}").isNone),
    ("id token: at_hash matches OIDC Core §3.1.3.6 (SHA-256 for RS256/ES256/PS256, SHA-512 for EdDSA)",
      let tok := "jHkWEdUXMU1BwAsC4vtUsZwnNvTIxEl0z9K3vx5KF0Y"
      let h256 := IdToken.atHash .rs256 tok
      let h512 := IdToken.atHash .eddsa tok
      let xOpt : IdToken.Expect := { expect with atHash := .ifPresent ⟨tok⟩ }
      let xReq : IdToken.Expect := { expect with atHash := .required ⟨tok⟩ }
      -- OIDC Core §3.1.3.8 / RFC 7515: SHA-256 left-128-bit base64url of jHkWEd... is 77QmUPtjPfzWtF2AnpK9RQ
      h256 == "77QmUPtjPfzWtF2AnpK9RQ"
        && IdToken.atHash .es256 tok == h256 && IdToken.atHash .ps256 tok == h256
        && h512 != h256 && h512.length == 43
        && checked claims xOpt == none
        && checked { claims with atHash := some h256 } xOpt == none
        && checked { claims with atHash := some "wrong" } xOpt == some .atHash
        && checked claims xReq == some .atHash
        && checked { claims with atHash := some h256 } xReq == none
        && checked { claims with atHash := some "wrong" } xReq == some .atHash
        && (IdToken.check xReq { claims with atHash := some h512 } .eddsa).toOption.isSome
        && (IdToken.check xReq { claims with atHash := some h256 } .eddsa matches .error .atHash)
        && (readClaims "{\"iss\":\"i\",\"sub\":\"s\",\"aud\":\"a\",\"exp\":5,\"at_hash\":1}").isNone
        && ((reprStr (IdToken.AtHashCheck.ifPresent ⟨tok⟩)).splitOn tok).length == 1
        && ((reprStr (IdToken.AtHashCheck.required ⟨tok⟩)).splitOn tok).length == 1),
    ("id token: a display name is of 1 to 64 allowed characters",
      (DisplayName.of? "Ada").isSome && (DisplayName.of? "").isNone
        && (DisplayName.of? "a\nb").isNone && (DisplayName.of? "a\u2066b").isNone
        && (DisplayName.of? (String.ofList (List.replicate 65 'a'))).isNone
        && (DisplayName.of? "\u00e9\u00e8").isSome
        && !DisplayName.allowed '\x7f' && !DisplayName.allowed '\u202a' && DisplayName.allowed '~'
        && DisplayName.allowed '\u2030') ]

def oauthRouter (cfg : SignIn.Config)
    (onSignedIn : String → Identity → Http.Ctx Unit → Http.HandlerM OAuthDummyDb String OAuthCmd Http.Response :=
      fun _ id _ =>
        return (Http.Response.text s!"{id.issuer} {id.subject} {id.email} {id.emailVerified} \
          name={(id.name.map (·.val)).getD "-"}")) :
    Http.Router OAuthDummyDb String OAuthCmd OAuth.Call OAuth.CallReply :=
  let openPolicy : Http.RoutePolicy := { csrf := false, securityHeaders := false }
  let rootSub : Http.SubRouter OAuthDummyDb String OAuthCmd Unit Unit OAuth.Call OAuth.CallReply := {
    name := "root"
    endpoints := [
      Http.Endpoint.read "root" (Http.Route.get .root) .anon
        (fun _ => return Http.Response.text "who?" 401) (policy := openPolicy)
    ]
  }
  -- At its default prefix: `edgeTests` checks the routes' defaults reach it.
  let authSub := OAuth.subRouter cfg
    (claimState := OAuthCmd.claimState) (onSignedIn := onSignedIn)
  Http.Router.of [rootSub.mount, authSub.mount]

/-- Two sign-ins at two prefixes are two sub-routers of two names, as their endpoints' names are
two: a router takes both. -/
def twoSignIns (cfg : SignIn.Config) : Http.Router OAuthDummyDb String OAuthCmd OAuth.Call OAuth.CallReply :=
  let signIn (prefixSegs : List String) (clean : ∀ seg ∈ prefixSegs, Http.Segment.Clean seg) :=
    OAuth.subRouter cfg prefixSegs clean (claimState := OAuthCmd.claimState)
      (onSignedIn := fun _ _ _ => return Http.Response.text "in")
  Http.Router.of [(signIn ["sign-in"] (by decide)).mount, (signIn ["admin", "sign-in"] (by decide)).mount]

def edgeTests : List (String × Bool) :=
  let r : Request := {
    method := .get, path := ["sign-in", "id", "callback"], query := [("code", "c"), ("state", "s")],
    headers := [("cookie", "a=b")] }
  let id : Identity := { issuer := "i", subject := "s", email := some "e", emailVerified := true }
  let rtr := oauthRouter { providers := [(oidc, client)], key }
  let matched (req : Request) : Option String := (rtr.route req).endpoint.map (·.name)
  [ ("oauth edge: the routes of sign-in",
      matched { method := .get, path := ["sign-in", "id"] } == some "sign-in.begin"
        && matched r == some "sign-in.callback"
        && matched { r with method := .post } == none
        && matched { method := .get, path := ["login", "id"] } == none
        && matched { method := .get, path := ["sign-in"] } == none),
    ("oauth edge: beginRoute and callbackRoute link to the endpoints a sign-in at their prefix serves, \
      by default the default subRouter's",
      let p : Http.Slug := ⟨"id", by decide⟩
      let get (route : Http.Route Http.Slug) : Request := { method := .get, path := route.path.print p }
      let two := twoSignIns { providers := [(oidc, client)], key }
      (OAuth.beginRoute).link p == "/sign-in/id" && (OAuth.callbackRoute).link p == "/sign-in/id/callback"
        && matched (get OAuth.beginRoute) == some "sign-in.begin"
        && matched (get OAuth.callbackRoute) == some "sign-in.callback"
        && ((two.route (get (OAuth.beginRoute ["admin", "sign-in"]))).endpoint.map (·.name))
          == some "admin/sign-in.begin"
        && ((two.route (get (OAuth.callbackRoute ["admin", "sign-in"]))).endpoint.map (·.name))
          == some "admin/sign-in.callback"),
    ("oauth edge: two sign-ins at two prefixes are two sub-routers of two names, and a router takes both",
      let two := twoSignIns { providers := [(oidc, client)], key }
      two.subRouters == ["sign-in", "admin/sign-in"] && two.subRoutersDistinct && two.routesDisjoint
        && rtr.subRouters == ["root", "sign-in"] && rtr.routesDisjoint),
    ("oauth edge: the redirect sets a __Host- cookie, HttpOnly, Lax, Secure, and over plain HTTP no prefix",
      let response := beginResponse (bindingCookie "lanes-sign-in" true {}) "https://x" "v"
      response.status == 302 && response.headers.contains ("location", "https://x")
        && response.headers.contains ("set-cookie",
          "__Host-lanes-sign-in=v; Path=/; Max-Age=600; HttpOnly; Secure; SameSite=Lax")
        && (beginResponse (bindingCookie "lanes-sign-in" false {}) "https://x" "v").headers.contains ("set-cookie",
          "lanes-sign-in=v; Path=/; Max-Age=600; HttpOnly; SameSite=Lax")),
    ("oauth edge: an identity from any of a provider's issuers names the first",
      let ids := ["https://id.example", "id.example"]
      Identity.under ids { id with issuer := "id.example" } == { id with issuer := "https://id.example" }
        && Identity.under ids { id with issuer := "https://id.example" }
          == { id with issuer := "https://id.example" }
        && Identity.under ids { id with issuer := "other" } == { id with issuer := "other" }),
    ("oauth edge: a secret is never printed",
      toString (⟨"s3cret"⟩ : Secret) == "<secret>"
        && ((toString (repr client)).splitOn "s3cret").length == 1
        && ((toString (repr ({ access := ⟨"tok"⟩, idToken := some ⟨"idt"⟩ } : Tokens))).splitOn "tok").length == 1
        && ((toString (repr ((ticketOf 0 0).grant key))).splitOn
          ((ticketOf 0 0).grant key).verifier.reveal).length == 1),
    ("oauth edge: endpoints are parsed into calls, and requireHttps rejects http://",
      Endpoint.parse "https://oauth2.googleapis.com/token"
          == some { https := true, host := "oauth2.googleapis.com", port := 443, path := ["token"],
                    query := [] }
        && Endpoint.parse "https://oauth2.googleapis.com/token" (requireHttps := true)
          == some { https := true, host := "oauth2.googleapis.com", port := 443, path := ["token"],
                    query := [] }
        && Endpoint.parse "http://127.0.0.1:8080/a/b%20c?x=1&y=2"
          == some { https := false, host := "127.0.0.1", port := 8080, path := ["a", "b c"],
                    query := [("x", "1"), ("y", "2")] }
        && Endpoint.parse "http://127.0.0.1:8080/token" (requireHttps := true) == none
        && (Endpoint.parse "https://api.github.com").any (·.path == [])
        && [ "ftp://a/b", "https://u@a/b", "https://a/b#f", "https://[::1]/", "/a", "https://a:0/" ].all
          (Endpoint.parse · |>.isNone)) ]

/-! The edge as a machine, against two browsers: the victim's, 0, and an attacker's, 1. A
browser's cookie is the ticket of the last sign-in it began, signed under the deployment's shared
key, while claimed callback states live durably in `OAuthDummyDb.oauthStates` across restarts and
only in-flight token exchanges (`asked`) are lost at a restart. The attacker presents the victim's
state, and has the victim's browser present its own (login CSRF); each browser replays. -/

namespace Model

inductive Told where
  | user
  | nothing
  | late
  deriving DecidableEq, Repr, Hashable

inductive In where
  | begin (state browser : Fin 2)
  | callback (browser state : Fin 2)
  | answered (browser : Fin 2) (told : Told)
  deriving DecidableEq, Repr, Hashable

inductive Out where
  | accepted (browser state : Fin 2)
  | refused (browser state : Fin 2) (why : String)
  deriving DecidableEq, Repr, Hashable

/-- `issued` and `accepted` are ghosts: pairs of a state and a browser. `jar` is the browsers'.
`asked` are the callbacks whose code is at the provider. `db` holds durable `OAuthStates` rows. -/
structure State where
  epoch : Nat := 0
  db : OAuthDummyDb := OAuthDummyDb.empty
  jar : List (Fin 2 × String) := []
  asked : List (Fin 2 × Fin 2 × Ticket) := []
  issued : List (Fin 2 × Fin 2) := []
  accepted : List (Fin 2 × Fin 2) := []
  deriving DecidableEq, Repr, Hashable

def ticket (i : Fin 2) : Ticket := { provider := "p", state := s!"s{i}", expires_ms := 10 }

def sharedKey : Hmac.Key := .of "shared key, thirty-two bytes or more of it".toUTF8

def source : Source := .userApi [] fun _ => .ok { issuer := "p", subject := "u" }

def Told.answer : Told → Except Client.Failure Response
  | .user => .ok (.text "{\"access_token\":\"a\",\"token_type\":\"Bearer\"}")
  | .late => .ok (.text "{\"access_token\":\"a\",\"token_type\":\"Bearer\"}")
  | .nothing => .error .timedOut

def Told.at_ms : Told → Nat
  | .user => 0
  | .nothing => 0
  | .late => 10

def finished (t : Ticket) (told : Told) : Except OAuth.Refusal Identity :=
  match Callback.exchanged source told.answer with
  | .error why => .error why
  | .ok (.keys ..) => .error .malformed
  | .ok (.users _ read _) =>
    match Callback.told read [] with
    | .error why => .error why
    | .ok id => Callback.finish told.at_ms t id

/-- The edge: validates purely (`Callback.validate`), claims `ticket.state` durably in `s.db`
(`Auth.Rows.OAuthStates.claim`), and loses only in-flight exchanges (`asked`) across a restart. -/
def signInStep (s : State) : In → State × List Out
  | .begin i b =>
    ({ s with issued := (i, b) :: s.issued,
              jar := (b, ((ticket i).toCookie sharedKey).getD "") :: s.jar.filter (·.1 != b) }, [])
  | .callback b i =>
    match Callback.validate sharedKey "p" client 0 (s.jar.lookup b)
        [("code", "c"), ("state", (ticket i).state)] with
    | .error why => (s, [.refused b i why.describe])
    | .ok x =>
      let (claimed, db) := claimStatePure s.db x.ticket.state (Int64.ofNat x.ticket.expires_ms)
      if claimed then
        ({ s with db, asked := s.asked ++ [(b, i, x.ticket)] }, [])
      else
        ({ s with db }, [.refused b i OAuth.Refusal.used.describe])
  | .answered b told =>
    match s.asked.find? (·.1 == b) with
    | none => (s, [])
    | some (_, i, t) =>
      let s := { s with asked := s.asked.erase (b, i, t) }
      match finished t told with
      | .ok _ =>
        ({ s with accepted := (i, b) :: s.accepted }, [.accepted b i])
      | .error why => (s, [.refused b i why.describe])

def signInRecover (s : State) : State :=
  { s with epoch := s.epoch + 1, asked := [] }

/-- Each input of `inputs` fed at most once, in any order, beside the outputs emitted so far. -/
def check (inputs : List In) (reached : List (String × (State → List Out → Bool))) :=
  let m : Check.Machine (State × (List In × List Out)) (Option In) := {
    init := [({}, (inputs, []))]
    next := fun (s, left, outs) =>
      let ins := left.eraseDups.map fun x =>
        let (s', more) := signInStep s x
        (some x, (s', (left.erase x, outs ++ more)))
      let restart := if s.epoch == 0 then [(none, (signInRecover s, (left, outs)))] else []
      ins ++ restart }
  Check.search m
    ([ .always "no state is accepted more often than it was issued" fun w =>
        let s := w.1
        [0, 1].all fun (i : Fin 2) =>
          (s.accepted.filter (·.1 == i)).length ≤ (s.issued.filter (·.1 == i)).length,
      .always "a state is accepted only from the browser it was issued to" fun w =>
        let s := w.1
        s.accepted.all (s.issued.contains ·) ]
      ++ reached.map fun (name, p) => .sometimes name fun w => p w.1 w.2.2)

set_option compiler.extract_closed false in
/-- The attacker presents the victim's state, and the victim's browser the attacker's. -/
def browsers (_ : Unit) :=
  check [.begin 0 0, .callback 0 0, .callback 1 0, .begin 1 1, .callback 0 1, .answered 0 .user,
      .answered 1 .user]
    [ ("the attacker's browser, with no ticket, is refused the victim's state", fun _ out =>
        out.contains (.refused 1 0 OAuth.Refusal.unknownState.describe)),
      ("the attacker's browser, with its own ticket, is refused the victim's state", fun _ out =>
        out.contains (.refused 1 0 OAuth.Refusal.otherBrowser.describe)),
      ("the victim's browser, with its own ticket, is refused the attacker's state", fun _ out =>
        out.contains (.refused 0 1 OAuth.Refusal.otherBrowser.describe)),
      ("the victim signs in, and the edge restarts", fun s out =>
        out.contains (.accepted 0 0) && s.epoch == 1) ]

set_option compiler.extract_closed false in
/-- Two callbacks of one state, each answered in time, late, or not at all. -/
def provider (_ : Unit) :=
  check [.begin 0 0, .callback 0 0, .callback 0 0, .answered 0 .user, .answered 0 .user,
      .answered 0 .late, .answered 0 .nothing]
    [ ("a second callback of one state is refused before reaching the provider", fun s out =>
        s.asked.length ≤ 1 && out.contains (.refused 0 0 OAuth.Refusal.used.describe)),
      ("a replay is refused", fun _ out =>
        out.contains (.accepted 0 0) && out.contains (.refused 0 0 OAuth.Refusal.used.describe)),
      ("a provider that does not answer refuses the sign-in", fun _ out =>
        out.contains (.refused 0 0 (OAuth.Refusal.token s!"no answer: {Client.Failure.timedOut}").describe)),
      ("a sign-in whose ticket expires while its code is exchanged is refused", fun _ out =>
        out.contains (.refused 0 0 OAuth.Refusal.expired.describe)) ]

end Model

set_option compiler.extract_closed false in
def spawnModelChecks (_ : Unit) :=
  (Task.spawn Model.browsers, Task.spawn Model.provider)

def reportModelChecks {S L : Type} (browsers provider : Check.Report S L) :
    List (String × Bool) :=
  [ ("oauth model: no replay and no state from another browser, under every order and a restart",
      browsers.ok),
    ("oauth model: no state twice whatever the provider answers two callbacks at once, and a restart",
      provider.ok),
    ("oauth model: the checks are not vacuous: each reaches its four witnesses",
      browsers.witnesses.length == 4 && provider.witnesses.length == 4) ]

set_option compiler.extract_closed false in
def modelTests (_ : Unit) : List (String × Bool) :=
  let (b, p) := spawnModelChecks ()
  reportModelChecks b.get p.get

/-- The callback clears the ticket cookie where a retry of it cannot succeed, and keeps it where
one can: a `claimState` that failed changed nothing, so it is answered `503` with the cookie kept,
and the same callback again signs in. Once the state is claimed, a fault is a sign-in to begin
again, or, when it may have signed the user in, a `504` that says so. -/
def callbackFaultTests : List (String × Bool) :=
  let cfg : SignIn.Config := { providers := [(oidc, client)], key, secure := false }
  let (_, cookie) := (begin settings key oidc client 1000 (stateOf 0)).getD ("", "")
  let t := ticketOf 0 1000
  let req : Request := {
    method := .get, path := ["sign-in", "id", "callback"],
    query := [("code", "c"), ("state", t.state)],
    headers := [("cookie", s!"lanes-sign-in={cookie}")], arrived_ms := 2000 }
  let id : Identity := { issuer := "i", subject := "s" }
  let lb (router : Http.Router OAuthDummyDb String OAuthCmd OAuth.Call OAuth.CallReply) :=
    Http.Loopback.ofSchema router oauthCmdHandler.run OAuthDummyDb.empty
      (outside := Mem.held (Rpc.Fake.stateless fun _ => .answer (.ok id)))
  let plainLb := lb (oauthRouter cfg)
  let answer (l : Http.Loopback OAuthDummyDb String OAuthCmd OAuth.Call OAuth.CallReply) :=
    (l.send req).2
  let cleared (r : Response) : Bool := (r.headers.filter (·.1 == "set-cookie")).any fun (_, c) =>
    c.startsWith "lanes-sign-in=;" && c.contains "Max-Age=0"
  let body (r : Response) : String := String.fromUTF8! r.body
  let signedIn := answer plainLb
  let aborted := answer { plainLb with runCmd := fun _ _ _ _ => .aborted "no" }
  let failedLb := { plainLb with runCmd := fun _ _ _ _ => .failed .unavailable }
  let (afterFailed, failed) := failedLb.send req
  let retried := (({ afterFailed with runCmd := plainLb.runCmd } :
    Http.Loopback OAuthDummyDb String OAuthCmd OAuth.Call OAuth.CallReply).send req).2
  let unknown := answer { plainLb with runCmd := fun _ _ _ _ => .unknown "lost" }
  let unanswered := answer { plainLb with outside := Mem.held Rpc.Fake.unanswered }
  let lateFailed := answer (lb (oauthRouter cfg (onSignedIn := fun _ _ _ => Http.HandlerM.fail .failed)))
  let lateUnknown := answer (lb (oauthRouter cfg (onSignedIn := fun _ _ _ => Http.HandlerM.fail .unknown)))
  let noProvider := (plainLb.send { req with path := ["sign-in", "nope", "callback"] }).2
  [ ("oauth callback: a sign-in is answered by onSignedIn, and clears the ticket cookie",
      signedIn.status == 200 && cleared signedIn),
    ("oauth callback: an abort of claimState is answered by onAbort, and clears the ticket cookie",
      aborted.status == 500 && body aborted == "sign-in failed" && cleared aborted),
    ("oauth callback: a claimState that failed is answered 503 with the cookie kept, and the same callback again signs in",
      failed.status == 503 && (body failed).contains Http.StoreFault.failed.message && !cleared failed
        && retried.status == 200 && cleared retried),
    ("oauth callback: a claimState whose outcome is unknown is answered 504, and clears the ticket cookie",
      unknown.status == 504 && (body unknown).contains Http.StoreFault.unknown.message
        && cleared unknown),
    ("oauth callback: a token exchange not answered after the state is claimed is a refusal to begin again",
      unanswered.status == 403 && (body unanswered).contains "not finished" && cleared unanswered),
    ("oauth callback: a failed store call of onSignedIn, after the state is claimed, is a refusal to begin again",
      lateFailed.status == 403 && (body lateFailed).contains "not finished" && cleared lateFailed),
    ("oauth callback: an onSignedIn whose outcome is unknown is answered 504, saying the user may be signed in",
      lateUnknown.status == 504 && (body lateUnknown).contains "may be signed in" && cleared lateUnknown),
    ("oauth callback: a callback of an unknown provider is answered 404, and clears the ticket cookie",
      noProvider.status == 404 && cleared noProvider),
    ("oauth begin: a sign-in is sent to its provider with its binding cookie, and one whose cookie \
      would pass Auth.box_max bytes is answered 500 with none",
      let long := String.ofList (List.replicate 4000 'p')
      let beginOf (lb : Http.Loopback OAuthDummyDb String OAuthCmd OAuth.Call OAuth.CallReply)
          (name : String) :=
        (lb.send { method := .get, path := ["sign-in", name], arrived_ms := 1000 }).2
      let sets (r : Response) := r.headers.any fun (n, c) => n == "set-cookie" && c.startsWith "lanes-sign-in=v2."
      let begun := beginOf plainLb "id"
      let tooLong := beginOf (lb (oauthRouter { cfg with providers := [({ oidc with name := long }, client)] })) long
      begun.status == 302 && sets begun
        && tooLong.status == 500 && !(tooLong.headers.any (·.1 == "set-cookie"))),
    ("oauth: the tickets these tests and the model take make binding cookies, none left empty",
      (begin settings key oidc client 1000 (stateOf 0)).isSome
        && (begin settings key oidc client 1000 (stateOf 1)).isSome
        && (begin settings key plain client 1000 (stateOf 0)).isSome
        && [0, 1].all fun (i : Fin 2) => ((Model.ticket i).toCookie Model.sharedKey).isSome) ]

def unitTests : List (String × Bool) :=
  flowTests ++ callbackTests ++ callbackFaultTests ++ keysTests ++ claimTests ++ edgeTests

def refreshTests : List (String × Bool) :=
  let keys0 := Auth.Keys.of key
  let key2 : Hmac.Key := .of "a second encryption key, at least thirty-two bytes".toUTF8
  let keysRot := keys0.rotate ⟨1, key2⟩
  let rt : Secret := ⟨"rt-super-secret-value-12345"⟩
  let atTok : Secret := ⟨"at-super-secret-value-67890"⟩
  let encRt := TokenCipher.encrypt keys0 "hub" "alice" .refresh rt
  let encAt := TokenCipher.encrypt keys0 "hub" "alice" .access atTok
  let db0 := OAuthDummyDb.empty
  let db1 := (runStateTxn db0 (Auth.Rows.OAuthTokens.store OAuthDummyDb.oauthTokensRef
    "hub" "alice" encRt (some encAt) 2000 (some "read:user") 1000)).map (·.2) |>.getD db0
  let encRt2 := TokenCipher.encrypt keys0 "hub" "alice" .refresh ⟨"rt-rotated"⟩
  let encAt2 := TokenCipher.encrypt keys0 "hub" "alice" .access ⟨"at-rotated"⟩
  let rotRes := runStateTxn db1 (Auth.Rows.OAuthTokens.rotate OAuthDummyDb.oauthTokensRef
    "hub" "alice" 0 encAt2 5000 (some encRt2) none 2000)
  let db2 := (rotRes.map (·.2)).getD db1
  let staleRot := runStateTxn db2 (Auth.Rows.OAuthTokens.rotate OAuthDummyDb.oauthTokensRef
    "hub" "alice" 0 encAt 9999 (some encRt) none 2500)
  let staleRev := runStateTxn db2 (Auth.Rows.OAuthTokens.revoke OAuthDummyDb.oauthTokensRef
    "hub" "alice" 0 2500)
  let revRes := runStateTxn db2 (Auth.Rows.OAuthTokens.revoke OAuthDummyDb.oauthTokensRef
    "hub" "alice" 1 3000)
  let db3 := (revRes.map (·.2)).getD db2
  let rotAfterRev := runStateTxn db3 (Auth.Rows.OAuthTokens.rotate OAuthDummyDb.oauthTokensRef
    "hub" "alice" 2 encAt2 9000 (some encRt2) none 4000)
  [ ("oauth refresh: TokenCipher encrypt/decrypt round-trip, key rotation, and AAD user/provider/kind binding",
      TokenCipher.decrypt? keys0 "hub" "alice" .refresh encRt == some rt
        && TokenCipher.decrypt? keysRot "hub" "alice" .refresh encRt == some rt
        && (encRt.splitOn rt.reveal).length == 1
        && TokenCipher.decrypt? keys0 "hub" "bob" .refresh encRt == none
        && TokenCipher.decrypt? keys0 "other" "alice" .refresh encRt == none
        && TokenCipher.decrypt? keys0 "hub" "alice" .access encRt == none
        && TokenCipher.decrypt? (Auth.Keys.of key2) "hub" "alice" .refresh encRt == none),
    ("oauth refresh: TokenCipher preserves v1 key/nonce derivation and decrypts pre-upgrade ciphertexts",
      let preUpgradeV1 :=
        "v1.0.4voMfCkf96Af8ZvOTMvftyz7BEEBqtuCVSHfnTENrTl4eykgEnoVYJV_yMuo4TC3e24cM3Y5VA"
      TokenCipher.decrypt? keys0 "hub" "alice" .refresh preUpgradeV1 == some rt
        && encRt == preUpgradeV1),
    ("oauth refresh: Refresh.request builds RFC 6749 §6 form body with optional scope",
      Refresh.request client rt == [("grant_type", "refresh_token"), ("refresh_token", rt.reveal),
          ("client_id", "app"), ("client_secret", "s3cret")]
        && Refresh.request client rt (some "read:user") ==
          [("grant_type", "refresh_token"), ("refresh_token", rt.reveal),
           ("client_id", "app"), ("client_secret", "s3cret"), ("scope", "read:user")]),
    ("oauth refresh: Refresh.answer classifies refreshed, invalid_grant revoked, transient 5xx/429/network, and rejected 4xx",
      (Refresh.answer (.ok (.text "{\"access_token\":\"a2\",\"token_type\":\"Bearer\",\"expires_in\":1800,\"refresh_token\":\"r2\",\"scope\":\"s\"}"))
        == .refreshed ⟨"a2"⟩ (some 1800) (some ⟨"r2"⟩) (some "s"))
        && (Refresh.answer (.ok (.text "{\"error\":\"invalid_grant\"}" 400)) == .revoked "invalid_grant")
        && (Refresh.answer (.ok (.text "Service Unavailable" 503)) matches .transient _)
        && (Refresh.answer (.ok (.text "{\"error\":\"invalid_grant\"}" 500)) matches .transient _)
        && (Refresh.answer (.ok (.text "{\"error\":\"rate_limited\"}" 429)) matches .transient _)
        && (Refresh.answer (.ok (.text "{\"error\":\"temporarily_unavailable\"}" 400)) == .transient "temporarily_unavailable")
        && (Refresh.answer (.error .timedOut) matches .transient _)
        && (Refresh.answer (.ok (.text "{\"error\":\"invalid_client\"}" 401)) == .rejected "invalid_client")
        && (Refresh.answer (.ok (.text "{\"access_token\":\"a2\",\"token_type\":\"mac\"}" 200)) matches .rejected _)),
    ("oauth refresh: Repr of Refresh.Result and Tokens never leaks plaintext Secret values",
      let res := Refresh.Result.refreshed atTok (some 3600) (some rt) (some "read")
      let toks : Tokens := { access := atTok, refresh := some rt, expiresIn_s := some 3600 }
      let s1 := toString (repr res)
      let s2 := toString (repr toks)
      (s1.splitOn atTok.reveal).length == 1 && (s1.splitOn rt.reveal).length == 1
        && (s2.splitOn atTok.reveal).length == 1 && (s2.splitOn rt.reveal).length == 1),
    ("oauth refresh: Refresh.needsRefresh checks exact boundary around expiresAt_s - skew_s",
      !Refresh.needsRefresh 1000 1061 60
        && Refresh.needsRefresh 1000 1060 60
        && Refresh.needsRefresh 1000 1059 60),
    ("oauth refresh: OAuthTokens CAS rotate/revoke preserves newer grant on stale version and never resurrects revoked grant",
      (rotRes.map (·.1)) == some .applied
        && (db2.oauthTokens.get ("hub", "alice")).any (fun r =>
          r.state == .active && r.version == 1 && r.refreshTokenEnc == encRt2
            && r.accessTokenEnc == some encAt2 && r.expiresAt_s == 5000 && r.scope == some "read:user")
        && (staleRot.map (·.1)) == some .stale && (staleRot.map (·.2)) == some db2
        && (staleRev.map (·.1)) == some .stale && (staleRev.map (·.2)) == some db2
        && (revRes.map (·.1)) == some .applied
        && (db3.oauthTokens.get ("hub", "alice")).any (fun r =>
          r.state == .revoked && r.version == 2 && r.refreshTokenEnc == "" && r.accessTokenEnc == none)
        && (rotAfterRev.map (·.1)) == some .revoked
        && (rotAfterRev.map (·.2)) == some db3),
    ("oauth refresh: OAuthTokens.claimRefresh enforces durable lease, allows expiry takeover, rejects revoked/absent, and releaseRefreshLease clears lease under CAS",
      let claimAbsent := runStateTxn db0 (Auth.Rows.OAuthTokens.claimRefresh OAuthDummyDb.oauthTokensRef
        "hub" "alice" 1000 15)
      let claim1 := runStateTxn db1 (Auth.Rows.OAuthTokens.claimRefresh OAuthDummyDb.oauthTokensRef
        "hub" "alice" 1000 15)
      let dbClaimed := (claim1.map (·.2)).getD db1
      let claimInFlight := runStateTxn dbClaimed (Auth.Rows.OAuthTokens.claimRefresh OAuthDummyDb.oauthTokensRef
        "hub" "alice" 1010 15)
      let claimAtExpiry := runStateTxn dbClaimed (Auth.Rows.OAuthTokens.claimRefresh OAuthDummyDb.oauthTokensRef
        "hub" "alice" 1015 15)
      let dbTakeover := (claimAtExpiry.map (·.2)).getD dbClaimed
      let releaseStale := runStateTxn dbTakeover (Auth.Rows.OAuthTokens.releaseRefreshLease OAuthDummyDb.oauthTokensRef
        "hub" "alice" 1)
      let releaseOk := runStateTxn dbTakeover (Auth.Rows.OAuthTokens.releaseRefreshLease OAuthDummyDb.oauthTokensRef
        "hub" "alice" 2)
      let dbReleased := (releaseOk.map (·.2)).getD dbTakeover
      let claimAfterRelease := runStateTxn dbReleased (Auth.Rows.OAuthTokens.claimRefresh OAuthDummyDb.oauthTokensRef
        "hub" "alice" 1016 15)
      let dbClaimedAgain := (claimAfterRelease.map (·.2)).getD dbReleased
      let rotClearsLease := runStateTxn dbClaimedAgain (Auth.Rows.OAuthTokens.rotate OAuthDummyDb.oauthTokensRef
        "hub" "alice" 4 encAt2 5000 (some encRt2) none 1017)
      let dbAfterRot := (rotClearsLease.map (·.2)).getD dbClaimedAgain
      let claimRevoked := runStateTxn db3 (Auth.Rows.OAuthTokens.claimRefresh OAuthDummyDb.oauthTokensRef
        "hub" "alice" 4000 15)
      (claimAbsent.map (·.1)) == some .absent
        && (match claim1 with
            | some (.claimed r, _) => r.version == 1 && r.refreshLeaseUntil_s == 1015
            | _ => false)
        && (claimInFlight.map (·.1)) == some (.inFlight 1015)
        && (claimInFlight.map (·.2)) == some dbClaimed
        && (match claimAtExpiry with
            | some (.claimed r, _) => r.version == 2 && r.refreshLeaseUntil_s == 1030
            | _ => false)
        && (releaseStale.map (·.1)) == some .stale && (releaseStale.map (·.2)) == some dbTakeover
        && (releaseOk.map (·.1)) == some .applied
        && (dbReleased.oauthTokens.get ("hub", "alice")).any (fun r =>
            r.state == .active && r.version == 3 && r.refreshLeaseUntil_s == 0)
        && (match claimAfterRelease with
            | some (.claimed r, _) => r.version == 4 && r.refreshLeaseUntil_s == 1031
            | _ => false)
        && (rotClearsLease.map (·.1)) == some .applied
        && (dbAfterRot.oauthTokens.get ("hub", "alice")).any (fun r =>
            r.state == .active && r.version == 5 && r.refreshLeaseUntil_s == 0)
        && (claimRevoked.map (·.1)) == some .revoked
        && (claimRevoked.map (·.2)) == some db3) ]

set_option compiler.extract_closed false in
def tests (_ : Unit) : List (String × Bool) :=
  unitTests ++ modelTests () ++ refreshTests

/-! ## End to end, against the test kit's provider (`Lanes/Testing/OAuth.lean`) -/

open Lanes.Testing
open Lanes.Testing.OAuth (Fake Token User)

def newOAuthMemory : IO Db.Memory.Database := do
  let mem ← Db.Memory.Database.new
  match ← mem.declareSchema OAuthDummyDb.schema with
  | .ok () => return mem
  | .error ps =>
    mem.close
    throw (IO.userError s!"oauth schema failed: {", ".intercalate ps}")

def serveOAuthOn (signIn : SignIn) (store : Db.Store OAuthDummyDb String)
    (router : Http.Router OAuthDummyDb String OAuthCmd OAuth.Call OAuth.CallReply :=
      oauthRouter signIn.config) : Async Http.Running := do
  Http.serve
    (Http.Site.serve router store oauthCmdHandler.run
      (opts := { call := signIn.performCall }))
    { port := 0, cores := 1 }

def serveOAuth (signIn : SignIn) : Async Http.Running := do
  let mem ← newOAuthMemory
  try
    return (← serveOAuthOn signIn (mem.store OAuthDummyDb String)).alsoStop mem.close
  catch e =>
    mem.close
    throw e

def origin : String := "http://app.example"

def user : User := { subject := "user-1", email := some "u@example.com", name := some " Ada <L>\n" }

/-- Begins a sign-in in a browser of its own, plays the user who agrees at the provider, which
then issues a code whose ID token is as `token` says, and calls the callback back, with the
sign-in's ticket cookie, or `cookie` in its place (`some none`: no cookie), and the state, or
`state` in its place. The callback's answer is given, with its query and the ticket, to try
again. -/
def flow (app : UInt16) (p : Fake) (name : String) (token : Token) (who : User := user)
    (cookie : Option (Option String) := none) (state : Option String := none) :
    Async (Option Response × List (String × String) × String) := do
  let b ← Browser.new app origin
  let begun ← b.get ["sign-in", name]
  let binding := (← b.cookie "lanes-sign-in").getD ""
  match cookie with
  | some (some c) => b.keep { name := "lanes-sign-in", value := c }
  | some none => b.forget "lanes-sign-in"
  | none => pure ()
  let query := (← p.approve (location begun) who token).map fun (k, v) =>
    if k == "state" then (k, state.getD v) else (k, v)
  return (← b.get ["sign-in", name, "callback"] query, query, binding)

def refused (r : Option Response) (why : String) : Bool :=
  status r == 403 && shows r why

def live : Async (List (String × Bool)) := do
  unless ← Testing.OAuth.hasOpenssl do
    return ← Lanes.Testing.skip "oauth: the flow end to end" .openssl
  let p ← Fake.start
  try
    let found ← Testing.S3.follow (p.at ".well-known/openid-configuration") .get
    let discovered := Discovery.read (text found)
    let testKey := Hmac.Key.of "test-oauth-live-key, thirty-two bytes or more of it".toUTF8
    let signIn ← SignIn.start {
      providers := [(p.oidc "id", p.client origin "id"), (p.userApi "hub", p.client origin "hub"),
          ({ p.oidc "silent" with token := "http://127.0.0.1:1/token" }, p.client origin "silent"),
          ({ p.oidc "bare" with source := .idToken [p.issuer] (p.at "bare/jwks") },
            p.client origin "bare")]
        ++ (discovered.bind fun d => (d.provider "found").toOption.map fun prov =>
            (prov, p.client origin "found")).toList
      key := testKey
      secure := false, http := { timeout_ms := 5000 } }
    let app ← serveOAuth signIn
    let appPort := app.port
    try
      let (good, query, binding) ← flow appPort p "id" .good
      let again ← Browser.new appPort origin
      again.keep { name := "lanes-sign-in", value := binding }
      let replay ← again.get ["sign-in", "id", "callback"] query
      let (wrongState, _, _) ← flow appPort p "id" .good (state := some "forged")
      let (_, _, otherCookie) ← flow appPort p "id" .good (state := some "forged")
      let (otherBrowser, _, _) ← flow appPort p "id" .good (cookie := some (some otherCookie))
      let (noCookie, _, _) ← flow appPort p "id" .good (cookie := some none)
      let (expired, _, _) ← flow appPort p "id" .expired
      let (audience, _, _) ← flow appPort p "id" .wrongAudience
      let (issuer, _, _) ← flow appPort p "id" .wrongIssuer
      let (nonce, _, _) ← flow appPort p "id" .wrongNonce
      let (none_, _, _) ← flow appPort p "id" .algNone
      let (hs256, _, _) ← flow appPort p "id" .hs256
      let (unknownKid, _, _) ← flow appPort p "id" .unknownKid
      let (tampered, _, _) ← flow appPort p "id" .tampered
      let fetches ← p.jwksFetches.get
      let (viaDiscovery, _, _) ← flow appPort p "found" .good
      let viaApi ← Testing.OAuth.signIn (← Browser.new appPort origin) p "hub"
        { subject := "42", login := "octo", email := some "o@example.com" }
      let anon ← Browser.new appPort origin
      let forged ← anon.get [] (headers := [("x-lanes-identity-issuer", "https://id.example"),
        ("x-lanes-identity-subject", "admin"), ("x-lanes-identity-email-verified", "true")])
      let forgedError ← anon.get ["sign-in", "id", "callback"] [("error", "call 555"), ("state", "s")]
      let begun ← anon.get ["sign-in", "id"]
      let denied ← anon.get ["sign-in", "id", "callback"]
        [("error", "access_denied"), ("state", (get (queryOf (location begun)) "state").getD "")]
      let (silent, _, _) ← flow appPort p "silent" .good
      let (bare, _, _) ← flow appPort p "bare" .good
      let lateIn ← SignIn.start {
        providers := [({ p.userApi "late" with token := p.at "slow/api/token" }, p.client origin "late")]
        key := testKey
        settings := { ttl_ms := 2000 }, secure := false, http := { timeout_ms := 5000 } }
      let lateApp ← serveOAuth lateIn
      let late ← try
        Testing.OAuth.signIn (← Browser.new lateApp.port origin) p "late"
          { subject := "42", login := "octo" }
      finally
        lateApp.stop
      let unparsed ← (SignIn.start {
        providers := [({ p.oidc "id" with token := "ftp://id.example/token" }, p.client origin "id")]
        key := testKey }).toBaseIO
      let httpRejectedWhenSecure ← (SignIn.start {
        providers := [(p.oidc "id", p.client origin "id")]
        key := testKey, secure := true }).toBaseIO
      let preClaimIn ← SignIn.start {
        providers := [({ p.oidc "pre" with token := "http://127.0.0.1:1/token" }, p.client origin "pre")]
        key := testKey
        secure := false, http := { timeout_ms := 5000 } }
      let preMem ← newOAuthMemory
      let preStore := preMem.store OAuthDummyDb String
      let preClaimed ← try
        let preClaimApp ← serveOAuthOn preClaimIn preStore
        try
          let bPre ← Browser.new preClaimApp.port origin
          let begunPre ← bPre.get ["sign-in", "pre"]
          let qPre ← p.approve (location begunPre) user .good
          let stPre := (get qPre "state").getD ""
          discard <| preStore.txn "claimState" { now_ms := 0, seed := 0 }
            (Auth.Rows.OAuthStates.claim OAuthDummyDb.oauthStatesRef stPre 9999999999999)
          bPre.get ["sign-in", "pre", "callback"] qPre
        finally
          preClaimApp.stop
      finally
        preMem.close
      let faultMem ← newOAuthMemory
      let faulted ← try
        let faultApp ← serveOAuthOn signIn (faultMem.store OAuthDummyDb String)
          (oauthRouter signIn.config (onSignedIn := fun _ _ _ => Http.HandlerM.fail .failed))
        try
          let (r, _, _) ← flow faultApp.port p "id" .good
          pure r
        finally
          faultApp.stop
      finally
        faultMem.close
      let sharedKey := Hmac.Key.of "cluster-oauth-key, thirty-two bytes or more of it".toUTF8
      let inst1 ← SignIn.start {
        providers := [(p.oidc "id", p.client origin "id")]
        key := sharedKey
        secure := false, http := { timeout_ms := 5000 } }
      let inst2 ← SignIn.start {
        providers := [(p.oidc "id", p.client origin "id")]
        key := sharedKey
        secure := false, http := { timeout_ms := 5000 } }
      let sharedMem ← newOAuthMemory
      let sharedStore := sharedMem.store OAuthDummyDb String
      let (clusterGood, clusterReplay) ← try
        let app1 ← serveOAuthOn inst1 sharedStore
        try
          let app2 ← serveOAuthOn inst2 sharedStore
          try
            let b1 ← Browser.new app1.port origin
            let begun1 ← b1.get ["sign-in", "id"]
            let clusterBinding := (← b1.cookie "lanes-sign-in").getD ""
            let loc1 := location begun1
            let q1 ← p.approve loc1 user .good
            let clusterGood ← b1.get ["sign-in", "id", "callback"] q1
            let q2 ← p.approve loc1 user .good
            let replayB2 ← Browser.new app2.port origin
            replayB2.keep { name := "lanes-sign-in", value := clusterBinding }
            let clusterReplay ← replayB2.get ["sign-in", "id", "callback"] q2
            pure (clusterGood, clusterReplay)
          finally
            app2.stop
        finally
          app1.stop
      finally
        sharedMem.close
      let discResults ← do
        let pDisc ← Fake.start (sendIss := true) (localIssuer := true)
        try
          let discMismatch ← SignIn.discoverAt "https://wrong-issuer.example"
            (Discovery.url pDisc.issuer) (http := { timeout_ms := 5000 }) (requireHttps := false)
          let discHttps ← SignIn.discover pDisc.issuer (http := { timeout_ms := 5000 })
            (requireHttps := true)
          let provRes ← Provider.discover "disc" pDisc.issuer
            (scopes := ["openid", "email", "profile"]) (userInfo := .required)
            (http := { timeout_ms := 5000 }) (requireHttps := false)
          match provRes with
          | .error why =>
            pure [("oauth live discovery: Provider.discover succeeds (" ++ why.describe ++ ")", false)]
          | .ok prov =>
            let discSignIn ← SignIn.start {
              providers := [(prov, pDisc.client origin "disc")]
              key := testKey, secure := false, http := { timeout_ms := 5000 } }
            discSignIn.warmJwks
            let jwksAfterWarm ← pDisc.jwksFetches.get
            let discMem ← newOAuthMemory
            try
              let discRouter := oauthRouter discSignIn.config (onSignedIn := fun _ id _ =>
                return Http.Response.text
                  s!"{id.issuer} {id.subject} pic={id.picture.getD "-"} name={(id.name.map (·.val)).getD "-"}")
              let discApp ← serveOAuthOn discSignIn (discMem.store OAuthDummyDb String) discRouter
              try
                let userWithPic : User := { user with picture := some "https://id.example/avatar.png" }
                let (e2eGood, _, _) ← flow discApp.port pDisc "disc" .good (who := userWithPic)
                let jwksAfterLogin ← pDisc.jwksFetches.get
                let uiFetchesAfterLogin ← pDisc.userInfoFetches.get
                -- Callback missing RFC 9207 `iss` parameter is rejected when discovery advertises it
                let bNoIss ← Browser.new discApp.port origin
                let begunNoIss ← bNoIss.get ["sign-in", "disc"]
                let qNoIss := (← pDisc.approve (location begunNoIss) userWithPic .good).filter (·.1 != "iss")
                let missingIss ← bNoIss.get ["sign-in", "disc", "callback"] qNoIss
                -- UserInfo sub mismatch rejected (OIDC Core §5.3.4) without leaking access token
                pDisc.userInfoMode.set (.wrongSub "attacker")
                let (uiSubMismatch, _, _) ← flow discApp.port pDisc "disc" .good (who := userWithPic)
                -- UserInfo HTTP 500 error rejected cleanly without leaking access token
                pDisc.userInfoMode.set (.status 500)
                let (uiHttp500, _, _) ← flow discApp.port pDisc "disc" .good (who := userWithPic)
                -- UserInfo timeout rejected cleanly without leaking access token
                pDisc.userInfoMode.set (.slow 1500)
                let shortSignIn ← SignIn.start {
                  providers := [(prov, pDisc.client origin "disc")]
                  key := testKey, secure := false, http := { timeout_ms := 250 } }
                let shortApp ← serveOAuth shortSignIn
                let uiTimeout ← try
                  let (r, _, _) ← flow shortApp.port pDisc "disc" .good (who := userWithPic)
                  pure r
                finally
                  shortApp.stop
                pure [
                  ("oauth live discovery: end-to-end discovery, JWKS warm, RFC 9207 iss, token, JWKS verify, and UserInfo merge",
                    jwksAfterWarm == 1 && jwksAfterLogin == 1 && uiFetchesAfterLogin == 1
                      && status e2eGood == 200
                      && text e2eGood == s!"{pDisc.issuer} user-1 pic=https://id.example/avatar.png name=Ada <L>"),
                  ("oauth live discovery: RFC 9207 callback missing iss is refused when discovery requires it",
                    refused missingIss "did not name the provider's issuer"),
                  ("oauth live discovery: issuer mismatch in discovery document is rejected (OIDC Discovery §4.3)",
                    match discMismatch with
                    | .error (.issuerMismatch "https://wrong-issuer.example" actual) => actual == pDisc.issuer
                    | _ => false),
                  ("oauth live discovery: http:// discovery URL is rejected when requireHttps = true",
                    discHttps matches .error (.invalidUrl _)),
                  ("oauth live userinfo: sub mismatch is rejected (OIDC Core §5.3.4) without leaking tokens",
                    refused uiSubMismatch "subject mismatch" && !shows uiSubMismatch "at-code-"),
                  ("oauth live userinfo: HTTP 500 error is handled cleanly without leaking tokens",
                    refused uiHttp500 "status 500" && !shows uiHttp500 "at-code-"),
                  ("oauth live userinfo: timeout is handled cleanly without leaking tokens",
                    refused uiTimeout "no answer" && !shows uiTimeout "at-code-") ]
              finally
                discApp.stop
            finally
              discMem.close
        finally
          pDisc.stop
      -- End-to-end encrypted token storage, refresh/rotation, 401 retry, transient 503, and revocation
      let refreshMem ← newOAuthMemory
      let refreshLive ← try
        let store := refreshMem.store OAuthDummyDb String
        let tokenKey : Hmac.Key := .of "token-at-rest-encryption-key-thirty-two-bytes!".toUTF8
        let apiCfg : ApiClient.Config := { tokenKeys := Auth.Keys.of tokenKey }
        let hubProvider := p.userApi "hub"
        let hubClient := p.client origin "hub"
        let now_ms ← Clock.wallMs
        let (authUrl, bindingCookie) :=
          (OAuth.begin {} key hubProvider hubClient now_ms (stateOf 77)).getD ("", "")
        let hubUser : User := { subject := "42", login := "octo", email := some "o@example.com" }
        let cbQuery ← p.approve authUrl hubUser .good
        let exchange ← match Callback.validate key "hub" hubClient now_ms (some bindingCookie) cbQuery with
          | .ok x => pure x
          | .error why => throw (IO.userError s!"validate failed: {why.describe}")
        let (id, toks) ← match ← signIn.exchangeWithTokens hubProvider hubClient exchange with
          | .ok pair => pure pair
          | .error why => throw (IO.userError s!"exchangeWithTokens failed: {why.describe}")
        let storedRes ← SignIn.storeTokens apiCfg store OAuthDummyDb.oauthTokensRef "hub" id.subject toks
        -- Inspect raw DB row: ciphertext must not contain plaintext and wrong AAD must fail decryption
        let m0 : Moment := { now_ms, seed := 1 }
        let rawRow := match ← (store.query "test.get_row" m0
            (Auth.Rows.OAuthTokens.get OAuthDummyDb.oauthTokensRef "hub" id.subject)).block with
          | .ok r => r
          | _ => none
        let encryptedOk := match rawRow, toks.refresh with
          | some r, some rt =>
            (r.refreshTokenEnc.splitOn rt.reveal).length == 1
              && r.accessTokenEnc.any (fun a => (a.splitOn toks.access.reveal).length == 1)
              && TokenCipher.decrypt? apiCfg.tokenKeys "hub" id.subject .refresh r.refreshTokenEnc == some rt
              && TokenCipher.decrypt? apiCfg.tokenKeys "hub" "other-user" .refresh r.refreshTokenEnc == none
              && TokenCipher.decrypt? apiCfg.tokenKeys "other-prov" id.subject .refresh r.refreshTokenEnc == none
              && TokenCipher.decrypt? apiCfg.tokenKeys "hub" id.subject .access r.refreshTokenEnc == none
          | _, _ => false
        -- 1. API call with valid cached access token (0 refreshes)
        p.refreshCalls.set 0
        let protectedUrl := p.at "api/protected"
        let call1 ← signIn.callAsUser apiCfg store OAuthDummyDb.oauthTokensRef "hub" id.subject protectedUrl
        let callsAfter1 ← p.refreshCalls.get
        -- 2. Expire cached access token in DB + enable refresh-token rotation -> auto-refresh & persist rotated token
        let _ ← match rawRow with
          | some r => (store.txn "test.expire_row" m0
              (Auth.Rows.OAuthTokens.store OAuthDummyDb.oauthTokensRef
                r.provider r.subject r.refreshTokenEnc r.accessTokenEnc 0 r.scope 0)).block
          | none => pure (.ok ())
        p.setRefreshMode .rotate
        let call2 ← signIn.callAsUser apiCfg store OAuthDummyDb.oauthTokensRef "hub" id.subject protectedUrl
        let callsAfter2 ← p.refreshCalls.get
        let rowAfterRot := match ← (store.query "test.get_rot" m0
            (Auth.Rows.OAuthTokens.get OAuthDummyDb.oauthTokensRef "hub" id.subject)).block with
          | .ok r => r
          | _ => none
        let rotatedRt := rowAfterRot.bind fun r =>
          TokenCipher.decrypt? apiCfg.tokenKeys "hub" id.subject .refresh r.refreshTokenEnc
        let rotatedAt := rowAfterRot.bind fun r =>
          r.accessTokenEnc.bind (TokenCipher.decrypt? apiCfg.tokenKeys "hub" id.subject .access)
        let rotationOk :=
          (rotatedRt.any fun rt => toks.refresh.any fun oldRt => rt != oldRt)
            && (rotatedAt.any fun at' => at' != toks.access)
        -- 3. Invalidate access token on server while DB says unexpired -> /api/user & /api/emails return 401,
        --    and callAsUser triggers 1 bounded refresh + retry
        if let some at' := rotatedAt then p.expireAccess at'.reveal
        let expiredUserResp ← match rotatedAt with
          | some at' => Testing.S3.follow (p.at "api/user") .get (headers := [("authorization", s!"Bearer {at'.reveal}")])
          | none => pure none
        let expiredEmailsResp ← match rotatedAt with
          | some at' => Testing.S3.follow (p.at "api/emails") .get (headers := [("authorization", s!"Bearer {at'.reveal}")])
          | none => pure none
        p.setRefreshMode .normal
        let call3 ← signIn.callAsUser apiCfg store OAuthDummyDb.oauthTokensRef "hub" id.subject protectedUrl
        let callsAfter3 ← p.refreshCalls.get
        -- 3b. Concurrent refresh-token rotation race (5 iterations): two callers race on an expired
        --     grant while the provider rotates refresh tokens; the durable refresh lease ensures only
        --     one caller hits the provider per race while the other waits and gets the fresh token
        p.setRefreshMode .rotate
        let mut raceAllOk := true
        for _ in [:5] do
          let rowBeforeRace := match ← (store.query "test.get_race" m0
              (Auth.Rows.OAuthTokens.get OAuthDummyDb.oauthTokensRef "hub" id.subject)).block with
            | .ok r => r
            | _ => none
          let _ ← match rowBeforeRace with
            | some r => (store.txn "test.expire_race" m0
                (Auth.Rows.OAuthTokens.store OAuthDummyDb.oauthTokensRef
                  r.provider r.subject r.refreshTokenEnc r.accessTokenEnc 0 r.scope 0)).block
            | none => pure (.ok ())
          let callsBefore ← p.refreshCalls.get
          let tRace1 ← IO.asTask (signIn.callAsUser apiCfg store OAuthDummyDb.oauthTokensRef "hub" id.subject protectedUrl)
          let tRace2 ← IO.asTask (signIn.callAsUser apiCfg store OAuthDummyDb.oauthTokensRef "hub" id.subject protectedUrl)
          let race1 ← IO.ofExcept tRace1.get
          let race2 ← IO.ofExcept tRace2.get
          let callsAfter ← p.refreshCalls.get
          let rowAfterRace := match ← (store.query "test.after_race" m0
              (Auth.Rows.OAuthTokens.getActive OAuthDummyDb.oauthTokensRef "hub" id.subject)).block with
            | .ok r => r
            | _ => none
          let iterOk :=
            (match race1 with | .ok r => r.status == 200 | _ => false)
              && (match race2 with | .ok r => r.status == 200 | _ => false)
              && callsAfter == callsBefore + 1
              && rowAfterRace.any (fun r => r.state == .active && !r.refreshTokenEnc.isEmpty && r.refreshLeaseUntil_s == 0)
          if !iterOk then raceAllOk := false
        -- 4. Transient 503 on refresh must NOT revoke the stored grant and must release the lease
        let rowBefore503 := match ← (store.query "test.get_503" m0
            (Auth.Rows.OAuthTokens.get OAuthDummyDb.oauthTokensRef "hub" id.subject)).block with
          | .ok r => r
          | _ => none
        let _ ← match rowBefore503 with
          | some r => (store.txn "test.expire_503" m0
              (Auth.Rows.OAuthTokens.store OAuthDummyDb.oauthTokensRef
                r.provider r.subject r.refreshTokenEnc r.accessTokenEnc 0 r.scope 0)).block
          | none => pure (.ok ())
        p.setRefreshMode .transient503
        let call503 ← signIn.callAsUser apiCfg store OAuthDummyDb.oauthTokensRef "hub" id.subject protectedUrl
        let rowAfter503 := match ← (store.query "test.after_503" m0
            (Auth.Rows.OAuthTokens.getActive OAuthDummyDb.oauthTokensRef "hub" id.subject)).block with
          | .ok r => r
          | _ => none
        -- 5. invalid_grant revokes the stored grant and wipes its tokens
        p.setRefreshMode .revoke
        let callRevoked ← signIn.callAsUser apiCfg store OAuthDummyDb.oauthTokensRef "hub" id.subject protectedUrl
        let rowAfterRevoke := match ← (store.query "test.after_rev" m0
            (Auth.Rows.OAuthTokens.get OAuthDummyDb.oauthTokensRef "hub" id.subject)).block with
          | .ok r => r
          | _ => none
        let callsBeforeAfterRevoke ← p.refreshCalls.get
        let callAfterRevoke ← signIn.callAsUser apiCfg store OAuthDummyDb.oauthTokensRef "hub" id.subject protectedUrl
        let callsAfterAfterRevoke ← p.refreshCalls.get
        pure [
          ("oauth live: code exchange returns refresh token and storeTokens encrypts at rest with AAD binding",
            storedRes.isOk && toks.refresh.isSome && encryptedOk),
          ("oauth live: callAsUser calls protected API with cached access token without refreshing",
            (match call1 with | .ok r => r.status == 200 && ((String.fromUTF8? r.body).getD "").contains "\"subject\":\"42\"" | _ => false)
              && callsAfter1 == 0),
          ("oauth live: callAsUser auto-refreshes expired token and persists rotated refresh token",
            (match call2 with | .ok r => r.status == 200 && ((String.fromUTF8? r.body).getD "").contains "at-refreshed-" | _ => false)
              && callsAfter2 == 1 && rotationOk),
          ("oauth live: Fake.expireAccess rejects expired access tokens on /api/user and /api/emails",
            status expiredUserResp == 401 && status expiredEmailsResp == 401),
          ("oauth live: callAsUser retries once on 401 after refreshing an invalidated access token",
            (match call3 with | .ok r => r.status == 200 | _ => false) && callsAfter3 == 2),
          ("oauth live: concurrent refresh rotation race (5 iterations) single-flights via durable lease and both callers succeed",
            raceAllOk),
          ("oauth live: transient 503 during refresh returns refreshTransient, releases lease, and does NOT revoke stored grant",
            (call503 matches .error (.refreshTransient _))
              && rowAfter503.any (fun r => r.state == .active && !r.refreshTokenEnc.isEmpty && r.refreshLeaseUntil_s == 0)),
          ("oauth live: invalid_grant revokes stored grant, wipes tokens, and subsequent calls fail with noGrant",
            (callRevoked matches .error (.grantRevoked "invalid_grant"))
              && rowAfterRevoke.any (fun r => r.state == .revoked && r.refreshTokenEnc == "" && r.accessTokenEnc == none)
              && (callAfterRevoke matches .error .noGrant)
              && callsAfterAfterRevoke == callsBeforeAfterRevoke)
        ]
      finally
        refreshMem.close
      return [
        ("oauth live: a sign-in is begun with a redirect and a cookie, over plain HTTP without __Host-",
          begun.any fun r => r.status == 302
            && (r.headers.lookup "set-cookie").any fun c =>
              c.startsWith "lanes-sign-in=" && c.endsWith "Path=/; Max-Age=600; HttpOnly; SameSite=Lax"),
        ("oauth live: an OpenID Connect sign-in gives the system the identity with its name cleaned",
          status good == 200
            && text good == "https://id.example user-1 (some u@example.com) true name=Ada <L>"),
        ("oauth live: the same callback again is refused", refused replay "used already"),
        ("oauth live: a store fault of onSignedIn is a refusal to begin again, and clears the ticket cookie",
          refused faulted "not finished"
            && faulted.any fun r => (r.headers.filter (·.1 == "set-cookie")).any fun (_, c) =>
              c.startsWith "lanes-sign-in=;" && c.contains "Max-Age=0"),
        ("oauth live: a state never issued is refused", refused wrongState "another browser"),
        ("oauth live: a callback with another browser's ticket is refused",
          refused otherBrowser "another browser"),
        ("oauth live: a callback without a ticket is refused", refused noCookie "no sign-in waits"),
        ("oauth live: an expired ID token is refused", refused expired "expired"),
        ("oauth live: an ID token for another audience is refused", refused audience "audience"),
        ("oauth live: an ID token from another issuer is refused", refused issuer "issuer"),
        ("oauth live: an ID token for another nonce is refused", refused nonce "nonce"),
        ("oauth live: an ID token with alg none is refused", refused none_ "alg \"none\""),
        ("oauth live: HS256 with the RSA public key as its secret is refused",
          refused hs256 "alg \"HS256\""),
        ("oauth live: an ID token of a kid the set lacks is refused", refused unknownKid "unknownKey"),
        ("oauth live: an ID token whose payload was changed is refused", refused tampered "signature"),
        ("oauth live: the JWK Set is fetched once, an unknown kid within the wait included",
          fetches == 1),
        ("oauth live: the provider's discovery document, read by Discovery.read, names its endpoints",
          discovered.any fun d => d.issuer == p.issuer && d.authorize == p.authorization
            && d.token == p.at "oidc/token" && d.jwks == p.at "oidc/jwks" && d.algs == ["RS256"]
            && d.challenges == ["S256"]),
        ("oauth live: the provider its discovery document configures signs in",
          status viaDiscovery == 200
            && text viaDiscovery == "https://id.example user-1 (some u@example.com) true name=Ada <L>"),
        ("oauth live: a provider without ID tokens is asked its user API, the login its name without one",
          text viaApi == "https://hub.example 42 (some o@example.com) true name=octo"),
        ("oauth live: forged identity headers are ignored", status forged == 401),
        ("oauth live: the provider's error is a refusal", refused denied "access_denied"),
        ("oauth live: an error from a browser that began no sign-in is not told as the provider's",
          refused forgedError "no sign-in waits" && !shows forgedError "555"),
        ("oauth live: a token endpoint that does not answer is a refusal", refused silent "no answer"),
        ("oauth live: a provider whose JWK Set gives no keys is not lent another provider's",
          refused bare "unknownKey"),
        ("oauth live: a sign-in whose ticket expires while its code is exchanged is refused",
          refused late "took too long"),
        ("oauth live: a sign-in whose provider has a URL that cannot be called does not start",
          unparsed matches .error _),
        ("oauth live: SignIn.start rejects http:// provider URLs when secure = true",
          httpRejectedWhenSecure matches .error _),
        ("oauth live: state is claimed before contacting the provider token endpoint",
          refused preClaimed "used already"),
        ("oauth live: a callback replayed on a second instance sharing a key and store is refused via OAuthStates.claim",
          status clusterGood == 200 && refused clusterReplay "used already") ] ++ discResults ++ refreshLive
    finally
      app.stop
  finally
    p.stop

end LanesTests.OAuth
