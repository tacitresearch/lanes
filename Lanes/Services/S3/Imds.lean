/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.S3.Refresh

/-!
# A role's credentials, from where AWS gives them to a machine

Two sources, each a few HTTP calls whose answers are read here; the edge
(`Lanes/Services/S3/IO/Credentials.lean`) reads the clock, makes the call `Flow.turn` names
within the time it gives, and hands what the client gave or threw, as `classify` reads it, to
`Flow.next`. `Flow.turn` ends a fetch whose deadline has passed, and a fetch ends within
`Flow.calls_max` calls (`Flow.ends`).

- **An EC2 instance's metadata service, IMDSv2**: `PUT /latest/api/token` with the token's time
  to live in `X-aws-ec2-metadata-token-ttl-seconds`; then, with the token in
  `X-aws-ec2-metadata-token`, `GET /latest/meta-data/iam/security-credentials/` for the name of
  the instance's role, and `GET` of that name under it for the credentials. IMDSv1, a `GET`
  without a token, is never used, so an instance that requires tokens answers.
- **A container's credentials endpoint** (ECS, and EKS Pod Identity): one `GET` of the URL in
  `AWS_CONTAINER_CREDENTIALS_RELATIVE_URI` (under `http://169.254.170.2`) or
  `AWS_CONTAINER_CREDENTIALS_FULL_URI`, with `AWS_CONTAINER_AUTHORIZATION_TOKEN`, or the
  contents of the file `AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE` names, in `Authorization`. A
  full URI over plain HTTP is taken only for a loopback address or the two link-local addresses
  ECS and EKS use, as AWS's SDKs do.

Both answer the same JSON: `AccessKeyId`, `SecretAccessKey`, `Token` and `Expiration`, the last
in RFC 3339, and the metadata service a `Code` that must be `Success`.

Which of them a process uses is `Imds.chain`, the order AWS's SDKs look in: keys in the
environment, then a container's endpoint, then the instance's metadata service, unless
`AWS_EC2_METADATA_DISABLED` is `true`.
-/

@[expose] public section

namespace Lanes.S3.Imds

open Lanes Lanes.Http

inductive Source where
  /-- An instance's metadata service. `host` and `port` are for a test. -/
  | instance (tokenTtl_s : Nat := 21600) (host : String := "169.254.169.254") (port : UInt16 := 80)
  /-- A container's credentials endpoint: where, and the authorization token it wants. -/
  | container (endpoint : Client.Call) (authorization : Option Secret)

/-- How far a fetch has got. -/
inductive Flow where
  | start
  | token (token : Secret)
  | role (token : Secret) (role : String)
  | done (result : Except String (Refresh.Held SigV4.Credentials))

private def tokenHeader : String := "x-aws-ec2-metadata-token"

private def rolesPath : List String := ["latest", "meta-data", "iam", "security-credentials"]

def metadata (host : String) (port : UInt16) (request : Request) : Client.Call :=
  { host, port, scheme := .http, request }

/-- The call to make next, if any. -/
@[no_expose] def Flow.call : Source → Flow → Option Client.Call
  | .instance ttl host port, .start =>
    some (metadata host port
      { method := .put, path := ["latest", "api", "token"],
        headers := [("x-aws-ec2-metadata-token-ttl-seconds", toString ttl)] })
  | .instance _ host port, .token t =>
    some (metadata host port
      { method := .get, path := rolesPath ++ [""], headers := [(tokenHeader, t.reveal)] })
  | .instance _ host port, .role t name =>
    some (metadata host port
      { method := .get, path := rolesPath ++ [name], headers := [(tokenHeader, t.reveal)] })
  | .container endpoint auth, .start =>
    some { endpoint with request := { endpoint.request with
      headers := endpoint.request.headers ++ (auth.map (("authorization", ·.reveal))).toList } }
  | .instance .., .done _ => none
  | .container .., .token _ => none
  | .container .., .role .. => none
  | .container .., .done _ => none

/-- A name IAM allows for a role: letters, digits and `+=,.@_-`, up to 64 of them. -/
private def roleName? (s : String) : Option String :=
  let ok (c : Char) := c.isAlphanum || "+=,.@_-".contains c
  if 0 < s.length && s.length ≤ 64 && s.all ok then some s else none

/-- The body of a `200`, as text. -/
private def text? (r : Response) : Except String String :=
  if r.status != 200 then .error s!"answered {r.status}"
  else match String.fromUTF8? r.body with
    | some s => .ok s
    | none => .error "an answer that is not UTF-8"

/-- Milliseconds since the epoch of an RFC 3339 time. -/
private def millis? (s : String) : Option Nat := do
  let t ← TimeFormat.parseRfc3339 s
  let seconds := t.toUnix
  if seconds < 0 then none else some (seconds.toNat * 1000)

/-- The credentials in the JSON both sources answer. -/
@[no_expose] def readCredentials (body : String) : Except String (Refresh.Held SigV4.Credentials) := do
  let j ← Json.parse body
  if let .ok code := j.getObjValAs? String "Code" then
    unless code == "Success" do throw s!"the metadata service says {code}"
  let id ← j.getObjValAs? String "AccessKeyId"
  let secret ← j.getObjValAs? String "SecretAccessKey"
  let token := (j.getObjValAs? String "Token").toOption.getD ""
  let expiration ← j.getObjValAs? String "Expiration"
  let some expires_ms := millis? expiration | throw "an expiration that is not RFC 3339"
  if id.isEmpty || secret.isEmpty then throw "empty credentials"
  return { creds := { accessKeyId := id, secretAccessKey := ⟨secret⟩,
                      sessionToken := if token.isEmpty then none else some ⟨token⟩ }
           expires_ms }

/-- What the client gave for a call: the response, or why there is none. -/
def classify : Except IO.Error (Except Client.Failure Response) → Except String Response
  | .ok (.ok r) => .ok r
  | .ok (.error why) => .error (toString why)
  | .error _ => .error "the call could not be made"

/-- What the answer to the flow's call makes of it. No answer, or an answer refused, ends it. -/
@[no_expose] def Flow.next (source : Source) (flow : Flow) (answer : Except String Response) : Flow :=
  match answer with
  | .error why => .done (.error why)
  | .ok r =>
    match source, flow with
    | .instance .., .start =>
      match text? r with
      | .ok text =>
        let text := text.trimAscii.toString
        if text.isEmpty then .done (.error "an empty token") else .token ⟨text⟩
      | .error e => .done (.error ("the token: " ++ e))
    | .instance .., .token t =>
      match text? r with
      | .ok names =>
        match ((names.splitOn "\n").map (·.trimAscii.toString)).head?.bind roleName? with
        | some name => .role t name
        | none => .done (.error "no role")
      | .error e => .done (.error ("the role: " ++ e))
    | .instance .., .role .. | .container .., .start =>
      .done ((text? r).bind readCredentials)
    | .instance .., .done _ | .container .., .token _ | .container .., .role ..
    | .container .., .done _ => .done (.error "nothing was asked")

/-- What a fetch does next: a call, answered within `timeout_ms`, or its end. -/
inductive Turn where
  | call (call : Client.Call) (timeout_ms : Nat)
  | done (result : Except String (Refresh.Held SigV4.Credentials))

/-- The turn of a fetch `elapsed_ms` after its start: the flow's result; or, with a call to make,
the call within what is left of `deadline_ms` and no more than `timeout_ms`, the client's own, or
the fetch's end once nothing is left. -/
def Flow.turn (source : Source) (flow : Flow) (deadline_ms elapsed_ms timeout_ms : Nat) : Turn :=
  match flow with
  | .done result => .done result
  | .start | .token _ | .role .. =>
    match flow.call source with
    | none => .done (.error "nothing to ask")
    | some call =>
      if deadline_ms ≤ elapsed_ms then .done (.error "no answer by the deadline")
      else .call call (min timeout_ms (deadline_ms - elapsed_ms))

/-- The most calls a fetch makes: the token, the role's name, the credentials. -/
def Flow.calls_max : Nat := 3

/-- The calls a flow may still make. -/
def Flow.left : Flow → Nat
  | .start => 3
  | .token _ => 2
  | .role .. => 1
  | .done _ => 0

theorem Flow.next_left (source : Source) (flow : Flow) (answer : Except String Response) :
    (flow.next source answer).left ≤ flow.left - 1 := by
  cases answer with
  | error why => simp [Flow.next, Flow.left]
  | ok r =>
    cases source <;> cases flow <;> simp only [Flow.next]
    case instance.start =>
      cases text? r with
      | error e => simp [Flow.left]
      | ok text => dsimp only; split <;> simp [Flow.left]
    case instance.token =>
      cases text? r with
      | error e => simp [Flow.left]
      | ok names => dsimp only; split <;> simp [Flow.left]
    all_goals simp [Flow.left]

theorem Flow.run_left (source : Source) (answers : List (Except String Response)) (flow : Flow) :
    (answers.foldl (fun f a => Flow.next source f a) flow).left ≤ flow.left - answers.length := by
  induction answers generalizing flow with
  | nil => simp
  | cons a rest ih =>
    have h := ih (flow.next source a)
    have := Flow.next_left source flow a
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- What a fetch that made its calls gives. -/
def Flow.result : Flow → Except String (Refresh.Held SigV4.Credentials)
  | .done result => result
  | .start | .token _ | .role .. => .error "the fetch did not end"

/-- A fetch ends: after `calls_max` answers, whatever they are, the flow is done. -/
theorem Flow.ends (source : Source) (answers : List (Except String Response))
    (h : Flow.calls_max ≤ answers.length) :
    ∃ result, answers.foldl (fun f a => Flow.next source f a) Flow.start = Flow.done result := by
  have hl := Flow.run_left source answers Flow.start
  generalize answers.foldl (fun f a => Flow.next source f a) Flow.start = flow at hl
  simp only [Flow.calls_max] at h
  cases flow with
  | done result => exact ⟨result, rfl⟩
  | start | token _ | role _ _ => simp only [Flow.left] at hl; omega

/-- A call is made only before the deadline, and is given no more than what is left of it nor
than the client's timeout. -/
theorem Flow.turn_call {source : Source} {flow : Flow} {deadline_ms elapsed_ms timeout_ms : Nat}
    {call : Client.Call} {given_ms : Nat}
    (h : flow.turn source deadline_ms elapsed_ms timeout_ms = .call call given_ms) :
    flow.call source = some call ∧ elapsed_ms + given_ms ≤ deadline_ms ∧ 0 < deadline_ms - elapsed_ms
      ∧ given_ms ≤ timeout_ms := by
  unfold Flow.turn at h
  split at h
  · cases h
  all_goals
    split at h
    · cases h
    · rename_i hc
      split at h
      · cases h
      · cases h
        exact ⟨hc, by omega, by omega, Nat.min_le_left _ _⟩

/-! ## A container's endpoint, from its environment -/

private def ecsHost : String := "169.254.170.2"

/-- Plain HTTP is taken only for these: loopback (`127.0.0.0/8`, `::1`, `localhost`), ECS's and
EKS Pod Identity's link-local addresses, the last over IPv4 and IPv6. -/
private def plainAllowed (host : String) : Bool :=
  host == ecsHost || host == "169.254.170.23" || host == "fd00:ec2::23"
    || (Net.Address.of host).loopback

private def decodePair (pair : String) : Option (String × String) :=
  match pair.splitOn "=" with
  | [k] => (percentDecode k).map (·, "")
  | k :: v => do return (← percentDecode k, ← percentDecode ("=".intercalate v))
  | [] => none

/-- The call to the endpoint at `url`: its origin, path and query. -/
@[no_expose] def endpoint? (url : String) : Option Client.Call := do
  let (scheme, rest) ← match url.splitOn "://" with
    | [scheme, rest] => some (scheme, rest)
    | [] | [_] | _ :: _ :: _ :: _ => none
  let (authority, target) := match rest.splitOn "/" with
    | authority :: path => (authority, "/" ++ "/".intercalate path)
    | [] => (rest, "/")
  let (pathText, queryText) := match target.splitOn "?" with
    | [p] => (p, "")
    | p :: q => (p, "?".intercalate q)
    | [] => (target, "")
  let segments ← ((pathText.drop 1).toString.splitOn "/").mapM fun s => percentDecode s
  let query ← if queryText.isEmpty then some [] else (queryText.splitOn "&").mapM decodePair
  let call ← Client.Call.at (scheme ++ "://" ++ authority) { method := .get, path := segments, query }
  if call.scheme == .http && !plainAllowed call.host then none
  return call

/-- A container's source, from the environment's variables; the token file's contents, if
`AWS_CONTAINER_AUTHORIZATION_TOKEN_FILE` named one, as `tokenFile`. `none` when neither URI is
set, or the one set is not taken. -/
@[no_expose] def containerSource? (vars : Environment.Vars) (tokenFile : Option String := none) :
    Option Source :=
  let url := match vars.get "AWS_CONTAINER_CREDENTIALS_RELATIVE_URI" with
    | some relative => some ("http://" ++ ecsHost ++ relative)
    | none => vars.get "AWS_CONTAINER_CREDENTIALS_FULL_URI"
  let token := (tokenFile.map (·.trimAscii.toString)).orElse fun _ =>
    vars.get "AWS_CONTAINER_AUTHORIZATION_TOKEN"
  (url.bind endpoint?).map fun call => .container call ((token.filter (!·.isEmpty)).map (⟨·⟩))

/-! ## Where a process's credentials come from -/

inductive Origin where
  /-- Keys in the environment, used as they are: they do not expire, or their owner renews
  them. -/
  | keys (creds : SigV4.Credentials)
  /-- A role's, fetched from `source` and again before they expire. -/
  | role (source : Source)
  /-- None: no keys, no container's endpoint, and the metadata service turned off. -/
  | none

/-- Whether `AWS_EC2_METADATA_DISABLED` turns the metadata service off, as the SDKs read it. -/
def metadataDisabled (vars : Environment.Vars) : Bool :=
  (vars.get "AWS_EC2_METADATA_DISABLED").any (·.toLower == "true")

/-- Whether the environment names a container's endpoint, taken or not. -/
def containerAsked (vars : Environment.Vars) : Bool :=
  (vars.get "AWS_CONTAINER_CREDENTIALS_RELATIVE_URI").isSome
    || (vars.get "AWS_CONTAINER_CREDENTIALS_FULL_URI").isSome

/-- The first source, in the order AWS's SDKs look, that the environment's variables give: keys
(`SigV4.credentialsOf?`), then a container's endpoint (`containerSource?`, with the token file's
contents), then the instance's metadata service. A container's endpoint that is named and not
taken ends the chain with no credentials, as the SDKs fail there: the process is not signed in
as the instance's role, another principal, in its place. -/
def chain (vars : Environment.Vars) (tokenFile : Option String := none) : Origin :=
  match SigV4.credentialsOf? vars with
  | some creds => .keys creds
  | none =>
    match containerSource? vars tokenFile with
    | some source => .role source
    | none => if containerAsked vars || metadataDisabled vars then .none else .role .instance

theorem chain_keys {vars : Environment.Vars} {tokenFile : Option String}
    {creds : SigV4.Credentials} (h : SigV4.credentialsOf? vars = some creds) :
    chain vars tokenFile = .keys creds := by
  simp [chain, h]

theorem chain_container {vars : Environment.Vars} {tokenFile : Option String}
    {source : Source} (hk : SigV4.credentialsOf? vars = none)
    (hc : containerSource? vars tokenFile = some source) : chain vars tokenFile = .role source := by
  simp [chain, hk, hc]

theorem containerSource?_container {vars : Environment.Vars} {tokenFile : Option String}
    {s : Source} (h : containerSource? vars tokenFile = some s) :
    ∃ call auth, s = .container call auth := by
  simp only [containerSource?, Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  exact ⟨_, _, rfl⟩

/-- The metadata service is asked only when nothing comes before it, no container's endpoint is
named, and it is not turned off. -/
theorem chain_instance {vars : Environment.Vars} {tokenFile : Option String}
    (h : chain vars tokenFile = .role .instance) :
    SigV4.credentialsOf? vars = none ∧ containerAsked vars = false
      ∧ metadataDisabled vars = false := by
  unfold chain at h
  split at h
  · cases h
  · rename_i hk
    split at h
    · rename_i hc
      cases h
      obtain ⟨_, _, h⟩ := containerSource?_container hc
      cases h
    · refine ⟨hk, ?_⟩
      cases ha : containerAsked vars <;> cases hm : metadataDisabled vars <;> simp_all

end Lanes.S3.Imds
