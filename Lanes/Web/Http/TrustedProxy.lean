/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Basic

/-!
Trusted reverse-proxy CIDR resolution for `X-Forwarded-For`, `X-Forwarded-Proto`, and
`X-Forwarded-Host`, proved never to trust forwarded headers from untrusted peers
(`resolveClient_untrusted_ignores_xff`).
-/

@[expose] public section

namespace Lanes.Http

/-- Configuration of trusted reverse proxies whose `X-Forwarded-*` headers may be read. By default
only a proxy on the host itself is trusted (`Ip.Prefix.loopback`), so a local reverse proxy that
forwards the headers is read as it is, and a client reaching the server directly cannot be taken
for one; an empty `trustedCidrs` list ignores all forwarded headers. -/
structure TrustedProxyConfig where
  trustedCidrs : List Ip.Cidr := Ip.Prefix.loopback
  trustForwardedProto : Bool := true
  trustForwardedHost : Bool := false
  deriving DecidableEq, Repr

/-- Resolved client identity derived from `Request.peerAddr` and (only when trusted) forwarded
headers. -/
structure ClientInfo where
  clientIp : Option Ip.Addr
  proto : String
  host : Option String
  deriving DecidableEq, Repr

namespace TrustedProxyConfig

/-- Whether `ip` belongs to any configured trusted proxy CIDR. -/
def isTrusted (cfg : TrustedProxyConfig) (ip : Ip.Addr) : Bool :=
  cfg.trustedCidrs.any (·.contains ip)

/-- The addresses at the end of the `X-Forwarded-For` headers, in left-to-right order, from after
the last entry that is not an address (`unknown`, an address with a port): the walk from the
right stops there, so it never steps over a hop it cannot read onto an entry the client wrote. -/
def parseXff (req : Request) : List Ip.Addr :=
  let entries := (req.headerValues "x-forwarded-for").flatMap fun raw =>
    (raw.splitOn ",").map fun item => Ip.parse item.trimAscii.toString
  (entries.reverse.takeWhile (·.isSome)).reverse.filterMap id

/-- Resolve client IP, scheme, and host from `req.peerAddr` and `X-Forwarded-*` headers.
When `req.peerAddr` is `none` or outside `cfg.trustedCidrs`, all forwarded headers are ignored.
When `req.peerAddr` is trusted, `X-Forwarded-For` is walked right-to-left skipping trusted proxy
hops so a client cannot spoof an earlier hop. -/
@[no_expose] def resolveClient (cfg : TrustedProxyConfig) (req : Request) : ClientInfo :=
  match req.peerAddr with
  | none =>
    { clientIp := none, proto := "http", host := req.header? "host" }
  | some peer =>
    if !cfg.isTrusted peer then
      { clientIp := some peer, proto := "http", host := req.header? "host" }
    else
      let hops := parseXff req
      let clientIp :=
        match hops.reverse.find? (fun ip => !cfg.isTrusted ip) with
        | some ip => some ip
        | none =>
          match hops.head? with
          | some ip => some ip
          | none => some peer
      let proto :=
        if cfg.trustForwardedProto then
          match (req.singleHeader? "x-forwarded-proto").map (·.trimAscii.toString.toLower) with
          | some "https" => "https"
          | some "http" => "http"
          | _ => "http"
        else "http"
      let host :=
        if cfg.trustForwardedHost then
          (req.singleHeader? "x-forwarded-host").orElse (fun _ => req.header? "host")
        else req.header? "host"
      { clientIp, proto, host }

/-- **Untrusted peers cannot spoof client IP, scheme, or host via `X-Forwarded-*` headers.** -/
theorem resolveClient_untrusted_ignores_xff (cfg : TrustedProxyConfig) (req : Request)
    {peer : Ip.Addr} (hpeer : req.peerAddr = some peer) (huntrusted : cfg.isTrusted peer = false) :
    cfg.resolveClient req = { clientIp := some peer, proto := "http", host := req.header? "host" } := by
  simp [resolveClient, hpeer, huntrusted]

/-- **Requests with no known peer address never trust `X-Forwarded-*` headers.** -/
theorem resolveClient_none_peer_ignores_xff (cfg : TrustedProxyConfig) (req : Request)
    (hpeer : req.peerAddr = none) :
    cfg.resolveClient req = { clientIp := none, proto := "http", host := req.header? "host" } := by
  simp [resolveClient, hpeer]

/-- **When no trusted proxy CIDRs are configured, `resolveClient` always returns `req.peerAddr`.** -/
theorem resolveClient_empty_trusted_ignores_xff (cfg : TrustedProxyConfig) (req : Request)
    (hempty : cfg.trustedCidrs = []) :
    (cfg.resolveClient req).clientIp = req.peerAddr := by
  cases hpeer : req.peerAddr with
  | none => simp [resolveClient, hpeer]
  | some peer =>
    have hu : cfg.isTrusted peer = false := by simp [isTrusted, hempty]
    simp [resolveClient, hpeer, hu]

end TrustedProxyConfig

/-- Resolve client IP, scheme, and host for `req` under `cfg`. -/
def Request.resolveClient (req : Request) (cfg : TrustedProxyConfig) : ClientInfo :=
  cfg.resolveClient req

end Lanes.Http
