/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.S3
import LanesTests.Fake

/-!
The credentials' sources and the provider: the answers AWS documents read; the calls of IMDSv2;
a container's endpoint from its environment; and the provider against a fake metadata service
in the test, which refuses a request without a session token, names one role, and issues new
credentials at each fetch that expire within seconds, so the refresh runs; against outages, a
closed port, and a container's endpoint that checks its token. Then the S3 client signs with
the provider's credentials against the fake S3 of Lanes's tests.
-/

namespace Checks.Imds

open Lanes Lanes.Http Lanes.S3 Lanes.S3.Imds Std Std.Async

/-- The answer the EC2 documentation shows, its token shortened. -/
def documented : String :=
  "{\n  \"Code\" : \"Success\",\n  \"LastUpdated\" : \"2012-04-26T16:39:16Z\",\n"
    ++ "  \"Type\" : \"AWS-HMAC\",\n  \"AccessKeyId\" : \"ASIAIOSFODNN7EXAMPLE\",\n"
    ++ "  \"SecretAccessKey\" : \"wJalrXUtnFEMI/K7MDENG/bPxRfiCYEXAMPLEKEY\",\n"
    ++ "  \"Token\" : \"IQoJb3JpZ2luX2VjEXAMPLETOKEN\",\n  \"Expiration\" : \"2017-05-17T15:09:54Z\"\n}"

/-- The answer of a container's endpoint, as the ECS documentation shows it. -/
def container : String :=
  "{\"AccessKeyId\":\"ASIAEXAMPLE\",\"Expiration\":\"2026-11-27T20:00:00Z\",\
  \"RoleArn\":\"arn:aws:iam::123456789012:role/task\",\"SecretAccessKey\":\"s\",\"Token\":\"t\"}"

def ok (body : String) : Response := { status := 200, body := body.toUTF8 }

def env (pairs : List (String × String)) : Environment.Vars := pairs

def unitTests : List (String × Bool) :=
  let src : Source := .instance
  let start := Flow.start.call src
  let tokened := (Flow.start.next src (.ok (ok "AQAEAexample=="))).call src
  let roled := ((Flow.token ⟨"AQAEAexample=="⟩).next src (.ok (ok "lanes-app\n"))).call src
  [ ("imds: the documented answer is read, its expiry in milliseconds",
      match readCredentials documented with
      | .ok h => h.creds.accessKeyId == "ASIAIOSFODNN7EXAMPLE"
          && h.creds.secretAccessKey.reveal == "wJalrXUtnFEMI/K7MDENG/bPxRfiCYEXAMPLEKEY"
          && h.creds.sessionToken.map (·.reveal) == some "IQoJb3JpZ2luX2VjEXAMPLETOKEN"
          && h.expires_ms == 1495033794000
      | .error _ => false),
    ("imds: a container's answer is read the same way",
      (readCredentials container).toOption.any (·.creds.accessKeyId == "ASIAEXAMPLE")),
    ("imds: a Code other than Success, a bad expiry and missing keys are refused",
      (readCredentials (documented.replace "\"Success\"" "\"Failure\"")).toOption.isNone
        && (readCredentials (documented.replace "2017-05-17T15:09:54Z" "tomorrow")).toOption.isNone
        && (readCredentials "{\"AccessKeyId\":\"a\"}").toOption.isNone
        && (readCredentials "not json").toOption.isNone),
    ("imds: the token is asked for with PUT and a time to live, never a GET without one",
      start.any fun c => c.host == "169.254.169.254" && c.port == 80 && c.request.method == .put
        && c.request.target == "/latest/api/token"
        && c.request.headers == [("x-aws-ec2-metadata-token-ttl-seconds", "21600")]),
    ("imds: then the role, then its credentials, each with the token",
      (tokened.any fun c => c.request.target == "/latest/meta-data/iam/security-credentials/"
          && c.request.headers == [("x-aws-ec2-metadata-token", "AQAEAexample==")])
        && roled.any fun c => c.request.target == "/latest/meta-data/iam/security-credentials/lanes-app"
          && c.request.headers == [("x-aws-ec2-metadata-token", "AQAEAexample==")]),
    ("imds: a refused token, no role, a role IAM would not name, and no answer end the flow",
      (Flow.start.next src (.ok { status := 401 }) matches .done (.error _))
        && ((Flow.token ⟨"t"⟩).next src (.ok { status := 404 }) matches .done _)
        && ((Flow.token ⟨"t"⟩).next src (.ok (ok "a/b")) matches .done _)
        && (Flow.start.next src (.error "no answer") matches .done _)),
    ("imds: the client's answer is the response, its failure why there is none, and what it throws a call not made",
      (classify (.ok (.ok (ok "x")))).toOption.any (·.body == "x".toUTF8)
        && (match classify (.ok (.error .timedOut)) with
          | .error why => why == "no answer by the deadline" | .ok _ => false)
        && (match classify (.ok (.error (.noAddress "imds"))) with
          | .error why => why == "no address for imds" | .ok _ => false)
        && (match classify (.error (IO.userError "refused")) with
          | .error why => why == "the call could not be made" | .ok _ => false)),
    ("imds: why there is no answer is the flow's result",
      match (Flow.start.next src (.error "why")).result with
        | .error why => why == "why" | .ok _ => false),
    ("imds: a finished flow, or one a container's source never reaches, makes no call and ends on an answer",
      let c : Source := .container { host := "h", port := 80, request := { method := .get, path := [] } } none
      let done : Flow := .done (.error "x")
      let ended (f : Flow) := match f.result with
        | .error why => why == "nothing was asked" | .ok _ => false
      (done.call src).isNone && (done.call c).isNone && ((Flow.token ⟨"t"⟩).call c).isNone
        && ((Flow.role ⟨"t"⟩ "r").call c).isNone
        && ended (done.next src (.ok (ok "x"))) && ended (done.next c (.ok (ok "x")))
        && ended ((Flow.token ⟨"t"⟩).next c (.ok (ok "x")))
        && ended ((Flow.role ⟨"t"⟩ "r").next c (.ok (ok "x")))
        && [Flow.start, .token ⟨"t"⟩, .role ⟨"t"⟩ "r"].all fun f =>
          match f.result with
          | .error why => why == "the fetch did not end" | .ok _ => false),
    ("imds turn: a call is given what is left of the fetch's deadline, or the client's timeout when that is less",
      let given (f : Flow) (deadline_ms elapsed_ms timeout_ms : Nat) :=
        match f.turn src deadline_ms elapsed_ms timeout_ms with
        | .call c given_ms => if f.call src == some c then some given_ms else none
        | .done _ => none
      given .start 1000 0 5000 == some 1000 && given .start 1000 400 5000 == some 600
        && given (.token ⟨"t"⟩) 1000 999 5000 == some 1 && given (.role ⟨"t"⟩ "r") 1000 400 300 == some 300),
    ("imds turn: at the deadline and past it the fetch ends with no call, whatever is left to ask",
      [Flow.start, .token ⟨"t"⟩, .role ⟨"t"⟩ "r"].all fun f => [1000, 1001, 5000].all fun elapsed_ms =>
        match f.turn src 1000 elapsed_ms 5000 with
        | .done (.error why) => why == "no answer by the deadline"
        | .done (.ok _) | .call .. => false),
    ("imds turn: a flow that is done ends with its result, past the deadline too; one with nothing to ask ends",
      let c : Source := .container { host := "h", port := 80, request := { method := .get, path := [] } } none
      let said (s : Source) (f : Flow) (elapsed_ms : Nat) := match f.turn s 1000 elapsed_ms 5000 with
        | .done (.error why) => why | .done (.ok _) | .call .. => ""
      said src (.done (.error "x")) 0 == "x" && said src (.done (.error "x")) 2000 == "x"
        && said c (.token ⟨"t"⟩) 0 == "nothing to ask" && said c (.role ⟨"t"⟩ "r") 0 == "nothing to ask"),
    ("imds turn: three answers end a fetch, and two may not",
      let answers := [Except.ok (ok "AQAEAexample=="), .ok (ok "lanes-app\n"), .ok (ok documented)]
      Flow.calls_max == 3 && (answers.foldl (·.next src) Flow.start matches .done (.ok _))
        && ((answers.take 2).foldl (·.next src) Flow.start matches .role ..)),
    ("imds: a URL with no scheme, or two, is no endpoint",
      (endpoint? "169.254.170.23/v1").isNone && (endpoint? "http://a://b").isNone
        && (endpoint? "").isNone && (endpoint? "http://127.0.0.1/v1").isSome),
    ("imds: a relative URI is under ECS's address, with the authorization token",
      match containerSource? (env [("AWS_CONTAINER_CREDENTIALS_RELATIVE_URI", "/v2/credentials/abc"),
          ("AWS_CONTAINER_AUTHORIZATION_TOKEN", "tok")]) with
      | some s@(.container c _) => c.host == "169.254.170.2" && c.port == 80
          && (Flow.start.call s).any fun c => c.request.target == "/v2/credentials/abc"
            && c.request.headers == [("authorization", "tok")]
      | _ => false),
    ("imds: a full URI over HTTP only to loopback or the link-local addresses, over HTTPS anywhere",
      (containerSource? (env [("AWS_CONTAINER_CREDENTIALS_FULL_URI", "http://169.254.170.23/v1/credentials")])).isSome
        && (containerSource? (env [("AWS_CONTAINER_CREDENTIALS_FULL_URI", "http://127.0.0.1:8080/creds?x=1")])).isSome
        && (containerSource? (env [("AWS_CONTAINER_CREDENTIALS_FULL_URI", "http://example.com/creds")])).isNone
        && (containerSource? (env [("AWS_CONTAINER_CREDENTIALS_FULL_URI", "https://example.com/creds")])).isSome
        && (containerSource? (env [])).isNone),
    ("imds: EKS Pod Identity's IPv6 address is taken over HTTP, and a container's endpoint that \
      is named and not taken ends the chain: the instance's role is not used in its place",
      (endpoint? "http://[fd00:ec2::23]/v1/credentials").isSome
        && (chain (env [("AWS_CONTAINER_CREDENTIALS_FULL_URI", "http://[fd00:ec2::23]/v1/credentials")])
              matches .role (.container ..))
        && (chain (env [("AWS_CONTAINER_CREDENTIALS_FULL_URI", "http://creds.internal/x")])
              matches .none)
        && (chain (env [("AWS_CONTAINER_CREDENTIALS_RELATIVE_URI", "no-slash")]) matches .none)
        && (chain (env []) matches .role .instance)),
    ("imds: the token file's contents win over the variable",
      match containerSource? (env [("AWS_CONTAINER_CREDENTIALS_FULL_URI", "http://169.254.170.23/v1/credentials"),
          ("AWS_CONTAINER_AUTHORIZATION_TOKEN", "old")]) (some "from-file\n") with
      | some (.container _ (some t)) => t.reveal == "from-file"
      | _ => false),
    ("imds: credentials print nothing of their secrets",
      match readCredentials documented with
      | .ok h =>
        let r := reprStr h.creds
        (r.splitOn "EXAMPLEKEY").length == 1 && (r.splitOn "EXAMPLETOKEN").length == 1
          && (r.splitOn "<secret>").length == 3
      | .error _ => false) ]

/-- Which source a process's credentials come from, and how long what is signed with them
lasts. -/
def chainTests : List (String × Bool) :=
  let keys := [("AWS_ACCESS_KEY_ID", "AKIAEXAMPLE"), ("AWS_SECRET_ACCESS_KEY", "s")]
  let ecs := [("AWS_CONTAINER_CREDENTIALS_RELATIVE_URI", "/v2/credentials/abc")]
  [ ("credentials chain: keys in the environment come first, with their session token",
      match chain (env (keys ++ ("AWS_SESSION_TOKEN", "t") :: ecs)) with
      | .keys c => c.accessKeyId == "AKIAEXAMPLE" && c.sessionToken.map (·.reveal) == some "t"
      | _ => false),
    ("credentials chain: then a container's endpoint, then the instance's metadata service",
      (match chain (env ecs) with | .role (.container c _) => c.host == "169.254.170.2" | _ => false)
        && (match chain (env [("AWS_ACCESS_KEY_ID", "AKIAEXAMPLE")]) with
            | .role (.instance ..) => true
            | _ => false)),
    ("credentials chain: with the metadata service turned off there are none, and keys still come first",
      (match chain (env [("AWS_EC2_METADATA_DISABLED", "TRUE")]) with | .none => true | _ => false)
        && (match chain (env (("AWS_EC2_METADATA_DISABLED", "true") :: keys)) with
            | .keys _ => true
            | _ => false)),
    ("credentials chain: a variable set to the empty text is unset",
      (match chain (env [("AWS_ACCESS_KEY_ID", ""), ("AWS_SECRET_ACCESS_KEY", "s"),
          ("AWS_CONTAINER_CREDENTIALS_RELATIVE_URI", ""), ("AWS_EC2_METADATA_DISABLED", "true")]) with
        | .none => true
        | _ => false)
        && (match chain (env (("AWS_SESSION_TOKEN", "") :: keys)) with
            | .keys c => c.sessionToken.isNone
            | _ => false)),
    ("signing: a link or a form lasts as asked, or until its credentials expire, whichever is sooner",
      S3.expiryWithin ⟨900, by decide⟩ 1000 none == some ⟨900, by decide⟩
        && S3.expiryWithin ⟨900, by decide⟩ 1000 (some 121500) == some ⟨120, by decide⟩
        && S3.expiryWithin ⟨60, by decide⟩ 0 (some 3600000) == some ⟨60, by decide⟩
        && S3.expiryWithin ⟨900, by decide⟩ 1000 (some 1999) == none
        && S3.expiryWithin ⟨900, by decide⟩ 5000 (some 1000) == none) ]

/-! ## A fake metadata service -/

structure Metadata where
  /-- How long each credential issued is good for. -/
  life_s : Nat
  /-- Credentials requests answered `500` first. -/
  failures : IO.Ref Nat
  issued : IO.Ref Nat
  /-- A new key at each fetch, or the same one. -/
  rotate : Bool := true
  /-- Requests that came without a valid token, besides the token's own. -/
  untokened : IO.Ref Nat

def Metadata.new (life_s : Nat) (failures : Nat := 0) (rotate : Bool := true) : IO Metadata :=
  return { life_s, failures := ← IO.mkRef failures, issued := ← IO.mkRef 0, rotate,
           untokened := ← IO.mkRef 0 }

def keysOf (n : Nat) : SigV4.Credentials :=
  { accessKeyId := s!"ASIA{n}", secretAccessKey := ⟨s!"secret-{n}"⟩, sessionToken := some ⟨s!"token-{n}"⟩ }

def credentialsJson (n : Nat) (expires_s : Nat) : String :=
  let k := keysOf n
  s!"\{\"Code\":\"Success\",\"LastUpdated\":\"{Fake.rfc3339 (expires_s - 3600)}\",\"Type\":\"AWS-HMAC\",\
    \"AccessKeyId\":\"{k.accessKeyId}\",\"SecretAccessKey\":\"{k.secretAccessKey.reveal}\",\
    \"Token\":\"{(k.sessionToken.map (·.reveal)).getD ""}\",\"Expiration\":\"{Fake.rfc3339 expires_s}\"}"

def Metadata.handle (m : Metadata) (r : Request) : IO (Option Response) := do
  let token := "AQAE-session"
  if r.method == .put && r.target == "/latest/api/token" then
    return some (if (r.headers.lookup "x-aws-ec2-metadata-token-ttl-seconds").isSome
      then Fake.text 200 token else Fake.text 400 "")
  unless r.headers.lookup "x-aws-ec2-metadata-token" == some token do
    m.untokened.modify (· + 1)
    return some (Fake.text 401 "")
  match r.method, r.target with
  | .get, "/latest/meta-data/iam/security-credentials/" => return some (Fake.text 200 "lanes-app")
  | .get, "/latest/meta-data/iam/security-credentials/lanes-app" =>
    if (← m.failures.modifyGet fun n => (n, n - 1)) > 0 then return some (Fake.text 500 "")
    let n ← m.issued.modifyGet fun n => (if m.rotate then n else 0, n + 1)
    let now_s := (← Credentials.nowMs) / 1000
    return some (Fake.json 200 (credentialsJson n (now_s + m.life_s)))
  | _, _ => return some (Fake.text 404 "")

/-- A configuration for seconds, not hours: fetched 2.5 s before expiry, given up after one. -/
def quick : Refresh.Config :=
  { margin_ms := 2500, jitter_ms := 200, skew_ms := 500, deadline_ms := 1000, backoff_ms := 100,
    maxBackoff_ms := 800 }

def instanceAt (port : UInt16) : Source := .instance 21600 "127.0.0.1" port

def keyOf (p : Credentials.Provider) : IO (Option String) := do
  return (← p.read).map (·.accessKeyId)

def refreshes : Async (List (String × Bool)) := do
  let m ← Metadata.new 4
  let (server, port) ← Fake.serve m.handle
  let p ← Credentials.start (instanceAt port) quick
  let first ← Fake.waitFor 2000 do return (← keyOf p).isSome
  let firstKey ← keyOf p
  -- Expiring in four seconds, they are fetched again within two, and are never missing.
  let mut missing := false
  let mut changed := false
  for _ in [0:150] do
    let k ← keyOf p
    if k.isNone then missing := true
    if k.isSome && k != firstKey then changed := true; break
    Async.sleep 20
  let held ← p.state.get
  p.stop
  server.close
  let untokened ← m.untokened.get
  return [
    ("imds provider: credentials are fetched at once, with a session token",
      first && firstKey == some "ASIA0" && untokened == 0),
    ("imds provider: they are fetched again before they expire, and are never missing meanwhile",
      changed && !missing && (held.held.any fun h => h.creds.accessKeyId != "ASIA0")) ]

def outages : Async (List (String × Bool)) := do
  let m ← Metadata.new 3600 (failures := 3)
  let (server, port) ← Fake.serve m.handle
  let p ← Credentials.start (instanceAt port) quick
  let failedFirst ← Fake.waitFor 1000 do return (← p.failure).isSome
  let recovered ← Fake.waitFor 4000 do return (← keyOf p).isSome
  let clean ← p.failure
  p.stop
  -- One failure: the next fetch comes after the backoff of 100 ms, not at the next second.
  let once ← Metadata.new 3600 (failures := 1)
  let (onceServer, oncePort) ← Fake.serve once.handle
  let r ← Credentials.start (instanceAt oncePort) quick
  let start ← IO.monoMsNow
  let again ← Fake.waitFor 4000 do return (← keyOf r).isSome
  let againTook := (← IO.monoMsNow) - start
  r.stop
  onceServer.close
  server.close
  -- A port where nothing listens.
  let (closed, closedPort) ← Fake.serve fun _ => pure (some (Fake.text 200 ""))
  closed.close
  let q ← Credentials.start (instanceAt closedPort) quick
  let tried ← Fake.waitFor 30000 do return (← q.failure).isSome
  let nothing ← q.read
  let why ← q.failure
  let state ← q.state.get
  q.stop
  return [
    ("imds provider: after three failures it retries with a backoff, and gets credentials",
      failedFirst && recovered && clean.isNone),
    ("imds provider: after a failure the next fetch is made at the backoff's end, sooner than a second",
      again && againTook < 950),
    ("imds provider: with no service, no credentials, a reason, and a bounded wait",
      tried && nothing.isNone && why.isSome && state.backoff_ms ≤ quick.maxBackoff_ms) ]

/-- A metadata service that never answers: the fetch fails at its deadline when the client's
timeout is longer, and at the client's timeout when that is shorter. -/
def silent : Async (List (String × Bool)) := do
  let (server, port) ← Fake.serve fun _ => pure none
  let start ← IO.monoMsNow
  let p ← Credentials.start (instanceAt port) quick { timeout_ms := 4000 }
  let failed ← Fake.waitFor 3000 do return (← p.failure).isSome
  let took := (← IO.monoMsNow) - start
  p.stop
  let start ← IO.monoMsNow
  let q ← Credentials.start (instanceAt port) quick { timeout_ms := 100 }
  let cut ← Fake.waitFor 3000 do return (← q.failure).isSome
  let tookCut := (← IO.monoMsNow) - start
  q.stop
  server.close
  return [
    ("imds provider: a service that does not answer fails the fetch at its deadline",
      failed && quick.deadline_ms ≤ took && took < quick.deadline_ms + 1500),
    ("imds provider: a client's timeout shorter than the fetch's deadline holds",
      cut && tookCut < quick.deadline_ms - 400) ]

/-- A metadata service that answers each call in 400 ms: the three calls of a fetch take longer
than its deadline together, though each is within it, so the fetch fails and hands out none. -/
def unhurried : Async (List (String × Bool)) := do
  let m ← Metadata.new 3600
  let (server, port) ← Fake.serve fun r => do IO.sleep 400; m.handle r
  let p ← Credentials.start (instanceAt port) quick
  let failed ← Fake.waitFor 3000 do return (← p.failure).isSome
  let none_ ← keyOf p
  p.stop
  server.close
  return [
    ("imds provider: a fetch's deadline counts from its start, across its calls",
      failed && none_.isNone) ]

/-- Credentials that expire within seconds, from a provider then stopped: it asks for nothing
more, and hands out none once they are past their expiry less the skew. -/
def stopped : Async (List (String × Bool)) := do
  let m ← Metadata.new 3 (rotate := false)
  let (server, port) ← Fake.serve m.handle
  let p ← Credentials.start (instanceAt port) { quick with margin_ms := 0, jitter_ms := 0 }
  let got ← Fake.waitFor 2000 do return (← keyOf p).isSome
  -- The first fetch is synchronous. Stop the waiting worker with a refresh due so that
  -- skipping the stop check after wake would issue another call, even on a fast machine.
  let waiting ← Fake.waitFor 2000 do p.waiting
  let asked ← m.issued.get
  let calls ← p.state.modifyGet fun s => (s.nextCall, { s with phase := .waiting 0 })
  p.close
  let after ← p.state.get
  let expiredSoon ← Fake.waitFor 30000 do return (← keyOf p).isNone
  let later ← m.issued.get
  let expired ← keyOf p
  let signing ← p.current
  server.close
  return [
    ("imds provider: once stopped, it fetches nothing more",
      got && waiting && asked == 1 && later == asked && after.nextCall == calls),
    ("imds provider: credentials past their expiry less the skew are not handed out",
      got && expiredSoon && expired.isNone && signing.isNone) ]

def containerEndpoint : Async (List (String × Bool)) := do
  let handle (r : Request) : IO (Option Response) := do
    if r.target != "/v2/credentials/abc" then return some (Fake.text 404 "")
    unless r.headers.lookup "authorization" == some "Bearer-ish tok" do return some (Fake.text 401 "")
    let now_s := (← Credentials.nowMs) / 1000
    return some (Fake.json 200 (credentialsJson 7 (now_s + 3600)))
  let (server, port) ← Fake.serve handle
  let url := s!"http://127.0.0.1:{port}/v2/credentials/abc"
  let some good := containerSource? (env [("AWS_CONTAINER_CREDENTIALS_FULL_URI", url),
      ("AWS_CONTAINER_AUTHORIZATION_TOKEN", "Bearer-ish tok")])
    | return [("imds container: the source is made", false)]
  let some bad := containerSource? (env [("AWS_CONTAINER_CREDENTIALS_FULL_URI", url),
      ("AWS_CONTAINER_AUTHORIZATION_TOKEN", "wrong")])
    | return [("imds container: the source is made", false)]
  let p ← Credentials.start good quick
  let q ← Credentials.start bad quick
  let got ← Fake.waitFor 2000 do return (← keyOf p).isSome
  let triedBad ← Fake.waitFor 30000 do return (← q.failure).isSome
  let refused ← q.read
  p.close; q.close
  -- Token file takes precedence over env var and is re-read on refresh.
  let tokPath : System.FilePath := (← IO.FS.createTempDir) / "lanes-s3-tok.txt"
  IO.FS.writeFile tokPath "Bearer-ish tok\n"
  let (fileOrig, filePath) ← Credentials.originFrom (env [
      ("AWS_CONTAINER_CREDENTIALS_FULL_URI", url),
      ("AWS_CONTAINER_AUTHORIZATION_TOKEN", "wrong-env-token"),
      ("AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE", tokPath.toString)])
  let fileWon ← match fileOrig with
    | .role src =>
      let foundFile : Credentials.Found := .role (← Credentials.start src quick {} filePath)
      let ok := (← foundFile.source.read).map (·.accessKeyId) == some "ASIA7"
      foundFile.close
      pure ok
    | _ => pure false
  try IO.FS.removeFile tokPath catch _ => pure ()
  -- Static keys do not touch a nonexistent AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE.
  let (staticOrig, staticTok) ← Credentials.originFrom (env [
      ("AWS_ACCESS_KEY_ID", "AKIASTATIC"),
      ("AWS_SECRET_ACCESS_KEY", "secret-static"),
      ("AWS_CONTAINER_CREDENTIALS_FULL_URI", url),
      ("AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE", "/nonexistent/lanes-token-file")])
  let staticOk ← match staticOrig with
    | .keys creds =>
      let foundStatic : Credentials.Found := .keys creds
      let ok := (← foundStatic.source.read).map (·.accessKeyId) == some "AKIASTATIC" && staticTok.isNone
      foundStatic.close
      pure ok
    | _ => pure false
  server.close
  let key ← keyOf p
  return [
    ("imds container: the endpoint's credentials, with its authorization token",
      got && key == some "ASIA7"),
    ("imds container: a wrong token gets none", triedBad && refused.isNone),
    ("imds container: token file takes precedence over env token and Found.close stops cleanly", fileWon),
    ("imds container: static keys skip reading AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE", staticOk) ]

/-- The S3 client signs with the provider's credentials, which the fake S3 checks. -/
def s3 : Async (List (String × Bool)) := do
  let m ← Metadata.new 3600 (rotate := false)
  let (server, port) ← Fake.serve m.handle
  let p ← Credentials.start (instanceAt port) quick
  let _ ← Fake.waitFor 2000 do return (← keyOf p).isSome
  let (store, storePort, _) ← LanesTests.S3.fake (keysOf 0)
  let b := LanesTests.S3.bucketAt storePort
  let k := LanesTests.S3.key "thumbs/a.png"
  let put ← S3.exchange b p.source (.put k "png".toUTF8 (some "image/png")) LanesTests.S3.config
  let got ← S3.exchange b p.source (.get k) LanesTests.S3.config
  let none_ ← S3.exchange b (⟨pure none⟩ : SigV4.Source) (.get k) LanesTests.S3.config
  p.stop
  store.close; server.close
  return [
    ("s3 with the instance's role: a put and a get signed with its credentials and token",
      put.any (· matches .stored _) && got.any (· matches .object _ _)),
    ("s3 with no credentials: nothing is sent, and there is no answer", none_.isNone) ]

/-- What `X-Amz-Expires` a link says. -/
def expiresOf (link : String) : Option Nat :=
  ((link.splitOn "X-Amz-Expires=")[1]?).bind fun rest =>
    (String.ofList (rest.toList.takeWhile (· != '&'))).toNat?

/-- A form and a link signed at the moment with the instance role's credentials and their token,
which the fake S3 takes; the link lasts no longer than the credentials. -/
def signNow : Async (List (String × Bool)) := do
  let m ← Metadata.new 100 (rotate := false)
  let (server, port) ← Fake.serve m.handle
  let p ← Credentials.start (instanceAt port) quick
  let _ ← Fake.waitFor 2000 do return (← keyOf p).isSome
  let store ← Lanes.Testing.S3.Fake.start (keysOf 0) "videos"
  let b := store.bucket
  let k := LanesTests.S3.key "up/a.mp4"
  let policy : S3.Post.Policy :=
    { key := .exact k, length := ⟨1, 100, by decide, by decide⟩, expiry := ⟨900, by decide⟩ }
  let form ← S3.Post.formNow b p.source policy
  let posted ← match form with
    | some f => Lanes.Testing.S3.postForm f.url f.fields "a clip".toUTF8
    | none => pure none
  let link ← S3.presignNow b p.source .get k ⟨3600, by decide⟩
  let got ← match link with
    | some l => Lanes.Testing.S3.follow l .get
    | none => pure none
  let none_ ← S3.presignNow b (⟨pure none⟩ : SigV4.Source) .get k ⟨60, by decide⟩
  p.stop
  store.stop
  server.close
  return [
    ("s3 with the instance's role: a form signed at the moment, with the session token, uploads",
      (form.any fun f => f.fields.any (·.1 == "x-amz-security-token"))
        && posted.any (·.status == 204)),
    ("s3 with the instance's role: a link signed at the moment, with the session token, gets the file",
      (link.any fun l => (l.splitOn "X-Amz-Security-Token").length == 2)
        && (got.map (·.body)) == some "a clip".toUTF8),
    ("s3 with the instance's role: an hour asked, with 100 s of credentials left, the link lasts at most 100 s",
      (link.bind expiresOf).any fun e => 90 ≤ e && e ≤ 100),
    ("s3 with no credentials: no link", none_.isNone) ]

def live : Async (List (String × Bool)) := do
  return (← refreshes) ++ (← outages) ++ (← silent) ++ (← unhurried) ++ (← stopped) ++ (← containerEndpoint) ++ (← s3)
    ++ (← signNow)

end Checks.Imds
