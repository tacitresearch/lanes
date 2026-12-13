/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Wire
public import Lanes.Lib.Net.Url
public import Lanes.Lib.Encoding.Base64
public import Lanes.Data.Secret
public import Lanes.Lib.Environment

/-!
Pure HTTP `CONNECT` proxy configuration, URL and `NO_PROXY` parsing, target routing, `CONNECT`
request formatting, and bounded `CONNECT` response reading for the HTTPS client.
-/

@[expose] public section

namespace Lanes.Http.Client

inductive Scheme where
  | http
  /-- HTTP over TLS: the server's certificate is verified, and must be for the call's host. -/
  | https
  deriving DecidableEq, Repr, Hashable

namespace Proxy

/-- Basic authentication credentials for `Proxy-Authorization`. Printed as `<credentials>`. -/
structure Credentials where
  username : String
  password : Secret
  deriving DecidableEq, Hashable

instance : Repr Credentials where
  reprPrec _ _ := "<credentials>"

/-- Valid Basic auth credentials contain no `:` in the username and no ASCII control characters
(including CR, LF, NUL, and DEL) in either username or password. -/
def Credentials.valid (c : Credentials) : Bool :=
  !c.username.contains ':'
    && c.username.toList.all (fun ch => 32 ≤ ch.val && ch.val != 127)
    && c.password.reveal.toList.all (fun ch => 32 ≤ ch.val && ch.val != 127)

/-- Format `Basic <base64(user:pass)>`, or `none` if the credentials contain `:` in the username
or any control character. -/
private def Credentials.basicHeader? (c : Credentials) : Option String :=
  if c.valid then
    let raw := (c.username ++ ":" ++ c.password.reveal).toUTF8
    some ("Basic " ++ Base64.encode .std raw)
  else none

end Proxy

/-- Configuration for tunneling HTTPS calls through an HTTP `CONNECT` proxy. -/
structure Proxy where
  /-- Proxy IPv4/IPv6 literal (unbracketed) or DNS hostname. -/
  host : String
  /-- Proxy TCP port. -/
  port : UInt16 := 8080
  /-- Optional Basic authentication credentials sent in `Proxy-Authorization`. -/
  credentials : Option Proxy.Credentials := none
  /-- Hosts excluded from proxying (`NO_PROXY` / `no_proxy` rules). -/
  noProxy : List String := []
  deriving DecidableEq, Hashable, Repr

namespace Proxy

/-- Maximum response head size accepted from a `CONNECT` proxy. -/
def connectMaxHeadBytes : Nat := 16384

private def parsePort? (digits : String) : Option UInt16 :=
  (decimal? digits).filter (fun n => 0 < n && n < 65536) |>.map (·.toUInt16)

private def splitFirstColon (cs : List Char) : List Char × Option (List Char) :=
  let before := cs.takeWhile (· != ':')
  match cs.dropWhile (· != ':') with
  | [] => (before, none)
  | _ :: after => (before, some after)

private def parseUserinfo? (info : String) : Option Credentials := do
  let (rawUser, rawPass?) := splitFirstColon info.toList
  let username ← percentDecode (String.ofList rawUser) false
  let password ← match rawPass? with
    | none => some ""
    | some p => percentDecode (String.ofList p) false
  let creds : Credentials := { username, password := ⟨password⟩ }
  if creds.valid then some creds else none

private def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private def parseHost? : Url.Host → Option String
  | .ip (.v4 n) => some (String.ofList (Ip.print4 n.val))
  | .ip (.v6 n) => some (String.ofList (Ip.print6 n.val))
  | .name s => if s.isEmpty || s.contains '%' || !s.toList.all visible then none else some s

/-- Parse an HTTP proxy URL (`http://[user[:pass]@]host[:port][/]` or bare `[user[:pass]@]host[:port]`).
Rejects non-`http` schemes, paths other than `/`, queries, fragments, invalid ports, control
characters, and malformed credentials. -/
@[no_expose] def parse? (raw : String) : Option Proxy :=
  if raw.toList.any (fun c => c.val < 32 || c.val == 127) then none
  else
    let trimmed := raw.trimAscii.toString
    if trimmed.isEmpty then none
    else
      let withScheme := if hasSubstr trimmed "://" then trimmed else "http://" ++ trimmed
      match Url.parse withScheme with
      | none => none
      | some u =>
        if u.scheme != some "http" then none
        else if (u.path != "" && u.path != "/") || u.query.isSome || u.fragment.isSome then none
        else
          match u.authority with
          | none => none
          | some a =>
            let port? : Option UInt16 := match a.port with
              | none => some 80
              | some "" => none
              | some digits => parsePort? digits
            let creds? : Option (Option Credentials) := match a.userinfo with
              | none => some none
              | some info => (parseUserinfo? info).map some
            match parseHost? a.host, port?, creds? with
            | some host, some port, some credentials => some { host, port, credentials }
            | _, _, _ => none

/-- Split a comma-separated `NO_PROXY` / `no_proxy` list into trimmed non-empty entries. -/
private def parseNoProxy (raw : String) : List String :=
  (raw.splitOn ",").filterMap fun entry =>
    let t := entry.trimAscii.toString
    if t.isEmpty then none else some t

private def normalizeHost (host : String) : String :=
  let s := host.trimAscii.toString.toLower
  let unbracketed :=
    if s.startsWith "[" && s.endsWith "]" then String.ofList ((s.toList.drop 1).dropLast) else s
  if unbracketed.endsWith "." then String.ofList unbracketed.toList.dropLast else unbracketed

/-- A parsed `NO_PROXY` entry: wildcard (optionally port-qualified), CIDR prefix, or host/IP
pattern (optionally port-qualified). -/
inductive NoProxyRule where
  | wildcard (port : Option UInt16)
  | cidr (prefix_ : Ip.Prefix)
  | host (pattern : String) (port : Option UInt16)
  deriving DecidableEq

private def parseNoProxyRule (rule : String) : Option NoProxyRule :=
  let s := rule.trimAscii.toString.toLower
  -- `*.example.com`, as Go and Python write it, is `.example.com`: every name under it.
  let s := if s.startsWith "*." then String.ofList (s.toList.drop 1) else s
  if s.isEmpty then none
  else if s == "*" then some (.wildcard none)
  else if s.startsWith "*:" then
    (parsePort? (String.ofList (s.toList.drop 2))).map fun p => .wildcard (some p)
  else if s.contains '/' then
    match s.splitOn "/" with
    | [addrPart, bitsPart] =>
      let addr :=
        if addrPart.startsWith "[" && addrPart.endsWith "]" && addrPart.contains ':' then
          String.ofList ((addrPart.toList.drop 1).dropLast)
        else addrPart
      (Ip.Prefix.parse (addr ++ "/" ++ bitsPart)).map .cidr
    | _ => none
  else if s.startsWith "[" then
    match s.splitOn "]" with
    | [left, right] =>
      let host := String.ofList (left.toList.drop 1)
      if host.isEmpty then none
      else if right.isEmpty then some (.host host none)
      else if right.startsWith ":" then
        (parsePort? (String.ofList (right.toList.drop 1))).map fun p => .host host (some p)
      else none
    | _ => none
  else
    match s.splitOn ":" with
    | [host] =>
      let h := if host.endsWith "." then String.ofList host.toList.dropLast else host
      if h.isEmpty then none else some (.host h none)
    | [host, portStr] =>
      let h := if host.endsWith "." then String.ofList host.toList.dropLast else host
      if h.isEmpty then none else (parsePort? portStr).map fun p => .host h (some p)
    | _ =>
      if (Ip.parse6 s.toList).isSome then some (.host s none) else none

/-- Whether a single `NO_PROXY` entry matches `(host, port)`.
Supports `*` and `*:port` wildcards, IPv4/IPv6 CIDR prefixes, exact IP/host matching, `.domain`
suffix matching, `domain` exact-or-subdomain matching, and optional `:port` qualification. -/
private def matchesNoProxyRule (host : String) (port : UInt16) (rule : String) : Bool :=
  match parseNoProxyRule rule with
  | none => false
  | some (.wildcard rulePort?) =>
    match rulePort? with
    | none => true
    | some rp => rp == port
  | some (.cidr pfx) =>
    match Ip.parse (normalizeHost host) with
    | some tIp => pfx.contains tIp
    | none => false
  | some (.host ruleHost rulePort?) =>
    let portOk := match rulePort? with
      | none => true
      | some rp => rp == port
    if !portOk then false
    else
      let target := normalizeHost host
      if target.isEmpty then false
      else
        match Ip.parse target, Ip.parse ruleHost with
        | some tIp, some rIp => tIp == rIp
        | _, some _ => false
        | some _, none => false
        | none, none =>
          if ruleHost.startsWith "." then
            let bare := String.ofList (ruleHost.toList.drop 1)
            !bare.isEmpty && target.endsWith ruleHost
          else
            target == ruleHost || target.endsWith ("." ++ ruleHost)

/-- Whether `host:port` is excluded from proxying by `proxy.noProxy`. -/
@[no_expose] def bypasses (proxy : Proxy) (host : String) (port : UInt16 := 443) : Bool :=
  proxy.noProxy.any (matchesNoProxyRule host port)

/-- Pure routing decision: returns `some proxy` only for `.https` calls whose target is not
excluded by `proxy.noProxy`. -/
def route (proxy : Option Proxy) (scheme : Scheme) (host : String) (port : UInt16 := 443) :
    Option Proxy :=
  match scheme, proxy with
  | .https, some p => if p.bypasses host port then none else some p
  | _, _ => none

/-- Read `HTTPS_PROXY` / `https_proxy` and `NO_PROXY` / `no_proxy` from environment `vars`.
Uppercase takes precedence over lowercase when both are non-empty. Fails closed with an error if
`HTTPS_PROXY` / `https_proxy` is set to a malformed or unsupported URL instead of silently
bypassing the proxy. -/
@[no_expose] def ofVars (vars : Environment.Vars) : Except String (Option Proxy) :=
  match vars.get "HTTPS_PROXY" <|> vars.get "https_proxy" with
  | none => .ok none
  | some raw =>
    match parse? raw with
    | none => .error "invalid HTTPS_PROXY/https_proxy URL"
    | some proxy =>
      let noProxy := match vars.get "NO_PROXY" <|> vars.get "no_proxy" with
        | some s => parseNoProxy s
        | none => []
      .ok (some { proxy with noProxy })

/-- Characters permitted inside a `CONNECT` target host. -/
private def validAuthorityChar (c : Char) : Bool :=
  visible c && c != '/' && c != '?' && c != '#' && c != '@' && c != '\\'

/-- Format RFC 9110 §9.3.6 `authority-form` (`host:port`, bracketing IPv6 literals).
Rejects port 0, empty hosts, control characters, whitespace, delimiters, and invalid IPv6 brackets. -/
@[no_expose] def connectAuthority (host : String) (port : UInt16) : Option String :=
  if port == 0 || host.isEmpty || !host.toList.all validAuthorityChar then none
  else if host.startsWith "[" && host.endsWith "]" then
    let inner := (host.toList.drop 1).dropLast
    if (Ip.parse6 inner).isSome then some (host ++ ":" ++ toString port.toNat) else none
  else if host.contains '[' || host.contains ']' then none
  else if host.contains ':' then
    if (Ip.parse6 host.toList).isSome then some ("[" ++ host ++ "]:" ++ toString port.toNat)
    else none
  else some (host ++ ":" ++ toString port.toNat)

/-- Lines of the HTTP/1.1 `CONNECT` request head, or `none` if host, port, or credentials are invalid. -/
@[no_expose] def connectLines (targetHost : String) (targetPort : UInt16)
    (credentials : Option Credentials := none) : Option (List String) := do
  let auth ← connectAuthority targetHost targetPort
  let authHeader ← match credentials with
    | none => some []
    | some c => (c.basicHeader?).map fun val => ["Proxy-Authorization: " ++ val]
  return ["CONNECT " ++ auth ++ " HTTP/1.1", "Host: " ++ auth] ++ authHeader

/-- Wire bytes for an HTTP/1.1 `CONNECT` request, or `none` if host, port, or credentials are invalid. -/
def connectRequest (targetHost : String) (targetPort : UInt16)
    (credentials : Option Credentials := none) : Option ByteArray :=
  (connectLines targetHost targetPort credentials).map fun lines =>
    ("\r\n".intercalate lines ++ "\r\n\r\n").toUTF8

/-- Outcome of reading a proxy's `CONNECT` response head. -/
inductive ConnectResult where
  /-- Proxy established the tunnel (2xx); `rest` holds any bytes received after `\r\n\r\n`. -/
  | established (status : Nat) (rest : ByteArray)
  /-- Proxy rejected the tunnel with a valid non-2xx HTTP status (e.g. `407`, `502`). -/
  | rejected (status : Nat)
  /-- Malformed HTTP, head exceeding the byte limit, or premature EOF. -/
  | malformed
  deriving DecidableEq, Repr

/-- Incremental reading state for a proxy's `CONNECT` response head. -/
inductive ConnectReading where
  | more
  | done (result : ConnectResult)
  deriving DecidableEq, Repr

/-- Parse the proxy's `CONNECT` response head incrementally within `limit` bytes.
Any 2xx status establishes the tunnel immediately after `\r\n\r\n` (RFC 9110 §9.3.6), preserving
any bytes received past the head in `rest`. Non-2xx, malformed, or oversized heads fail closed. -/
def readConnectResponse (limit : Nat) (bytes : ByteArray) (ended : Bool) : ConnectReading :=
  match readHeadFrom bytes (bytes.size + 1) 0 with
  | .done (some (resp, stop)) =>
    if stop ≤ limit then
      if 200 ≤ resp.status && resp.status < 300 then
        .done (.established resp.status (bytes.extract stop bytes.size))
      else
        .done (.rejected resp.status)
    else
      .done .malformed
  | .done none => .done .malformed
  | .more => if ended || limit < bytes.size then .done .malformed else .more

private theorem visible_of_validAuthorityChar {c : Char} (h : validAuthorityChar c = true) :
    visible c = true := by
  simp only [validAuthorityChar, Bool.and_eq_true] at h
  exact h.1.1.1.1.1

private theorem nat_toString_visible (n : Nat) : (toString n).toList.all visible = true := by
  refine List.all_eq_true.mpr fun c mem => visible_of_tokenChar ?_
  have digit : c ∈ Nat.toDigits 10 n := by
    simpa [Nat.toString_eq_repr, Nat.toList_repr] using mem
  simp [tokenChar, Char.isAlphanum, Nat.isDigit_of_mem_toDigits (by decide) (by decide) digit]

private theorem alphabet_char_visible (a : Base64.Alphabet) (v : Fin 64) :
    visible (a.char v) = true := by
  cases a <;> revert v <;> decide

private theorem pad_visible (e : Base64.Encoding) (n : Nat) :
    (Base64.pad e n).all visible = true := by
  unfold Base64.pad
  split
  · refine List.all_eq_true.mpr fun c mem => ?_
    rw [List.mem_replicate.mp mem |>.2]
    decide
  · rfl

private theorem encodeList_visible (e : Base64.Encoding) :
    ∀ bs : List UInt8, (Base64.encodeList e bs).all visible = true
  | [] => rfl
  | [_] => by simp [Base64.encodeList, alphabet_char_visible, pad_visible]
  | [_, _] => by simp [Base64.encodeList, alphabet_char_visible, pad_visible]
  | _ :: _ :: _ :: rest => by
    simp [Base64.encodeList, alphabet_char_visible, encodeList_visible e rest]

private theorem base64_encode_visible (e : Base64.Encoding) (b : ByteArray) :
    (Base64.encode e b).toList.all visible = true := by
  simpa [Base64.encode] using encodeList_visible e b.data.toList

private theorem all_plain_of_visible {cs : List Char} (h : cs.all visible = true) :
    cs.all plain = true :=
  List.all_eq_true.mpr fun c mem => plain_of_visible (List.all_eq_true.mp h c mem)

/-- Every formatted `CONNECT` authority consists solely of visible ASCII characters. -/
theorem connectAuthority_visible {host : String} {port : UInt16} {auth : String}
    (h : connectAuthority host port = some auth) :
    auth.toList.all visible = true := by
  unfold connectAuthority at h
  split at h
  · cases h
  · rename_i hok
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hok
    have hvalid : host.toList.all validAuthorityChar = true := by
      cases hc : host.toList.all validAuthorityChar <;> simp_all
    have hvis : host.toList.all visible = true :=
      List.all_eq_true.mpr fun c mem =>
        visible_of_validAuthorityChar (List.all_eq_true.mp hvalid c mem)
    split at h
    · dsimp only at h
      split at h
      · cases h
        simp only [String.toList_append, List.all_append, hvis, nat_toString_visible, Bool.and_eq_true]
        exact ⟨⟨trivial, by decide⟩, trivial⟩
      · cases h
    · split at h
      · cases h
      · split at h
        · split at h
          · cases h
            simp only [String.toList_append, List.all_append, hvis, nat_toString_visible, Bool.and_eq_true]
            exact ⟨⟨⟨by decide, trivial⟩, by decide⟩, trivial⟩
          · cases h
        · cases h
          simp only [String.toList_append, List.all_append, hvis, nat_toString_visible, Bool.and_eq_true]
          exact ⟨⟨trivial, by decide⟩, trivial⟩

/-- Every line of a formatted `CONNECT` head contains no control character other than tab
(so neither host nor credentials can inject CR/LF or extra headers). -/
theorem connectLines_plain {host : String} {port : UInt16} {creds : Option Credentials}
    {lines : List String} (h : connectLines host port creds = some lines) :
    ∀ line ∈ lines, line.toList.all plain = true := by
  unfold connectLines at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨auth, hauth, hrest⟩ := h
  have hauthPlain : auth.toList.all plain = true :=
    all_plain_of_visible (connectAuthority_visible hauth)
  cases creds with
  | none =>
    simp only [Option.bind_some, pure, Option.some.injEq, List.append_nil] at hrest
    subst hrest
    intro line mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · simp only [String.toList_append, List.all_append, Bool.and_eq_true]
      exact ⟨⟨by decide, hauthPlain⟩, by decide⟩
    · simp only [String.toList_append, List.all_append, Bool.and_eq_true]
      exact ⟨by decide, hauthPlain⟩
  | some c =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, pure, Option.some.injEq] at hrest
    obtain ⟨authHeader, ⟨val, hval, rfl⟩, rfl⟩ := hrest
    unfold Credentials.basicHeader? at hval
    split at hval
    · cases hval
      intro line mem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with (rfl | rfl) | rfl
      · simp only [String.toList_append, List.all_append, Bool.and_eq_true]
        exact ⟨⟨by decide, hauthPlain⟩, by decide⟩
      · simp only [String.toList_append, List.all_append, Bool.and_eq_true]
        exact ⟨by decide, hauthPlain⟩
      · simp only [String.toList_append, List.all_append, Bool.and_eq_true]
        exact ⟨by decide, ⟨by decide, all_plain_of_visible (base64_encode_visible .std _)⟩⟩
    · cases hval

/-- Reading a `CONNECT` response always finishes when the connection ends. -/
theorem readConnectResponse_ended (limit : Nat) (bytes : ByteArray) :
    readConnectResponse limit bytes true ≠ .more := by
  unfold readConnectResponse
  split
  · split
    · split <;> simp
    · simp
  · simp
  · simp

/-- `readConnectResponse` establishes a tunnel only on a 2xx HTTP status. -/
theorem readConnectResponse_established_2xx {limit : Nat} {bytes : ByteArray} {ended : Bool}
    {status : Nat} {rest : ByteArray}
    (h : readConnectResponse limit bytes ended = .done (.established status rest)) :
    200 ≤ status ∧ status < 300 := by
  unfold readConnectResponse at h
  split at h
  · split at h
    · split at h
      · rename_i h2xx
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2xx
        exact h2xx
      · cases h
    · cases h
  · cases h
  · split at h <;> cases h

/-- `readConnectResponse` asks for more bytes only while the buffer is within `limit`. -/
theorem readConnectResponse_limit {limit : Nat} {bytes : ByteArray} {ended : Bool}
    (h : readConnectResponse limit bytes ended = .more) :
    bytes.size ≤ limit := by
  unfold readConnectResponse at h
  split at h
  · split at h
    · split at h <;> cases h
    · cases h
  · cases h
  · split at h
    · cases h
    · rename_i hle
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hle
      omega

end Proxy

end Lanes.Http.Client
