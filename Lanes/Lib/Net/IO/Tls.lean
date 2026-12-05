/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Std.Sync.Mutex
public import Std.Data.HashMap
public import Lanes.Lib.Net.Ip

/-!
TLS sessions, from OpenSSL (`native/tls.c`). They do no IO: what arrives from the peer is handed
to `feed`, and what `take` gives is sent to it, so they sit under any socket. A client's session
(`Session.start`) always verifies the server's certificate, and the name it is for, except by
`Session.startChain`, which PostgreSQL's `require` asks for. It may offer ALPN protocols, and
gives the server's certificate for channel binding. A client's session started from `Trusted`,
certificates read once and cached per trust store, reads no file on cache hit. A server's session
(`Session.accept`) presents an `Identity` and answers ALPN with `http/1.1` only. TLS 1.2 or 1.3.
-/

@[expose] public section

namespace Lanes.Tls

/-- The certificates a server's must chain to. -/
inductive Trust where
  /-- The operating system's: the file `SSL_CERT_FILE` names, if it is set, or else the first of
  `systemFiles` there is. -/
  | system
  /-- Those in a PEM file, and no others. -/
  | file (path : System.FilePath)
  deriving DecidableEq, Repr, Hashable

/-- Where systems keep their trusted certificates, as Go's `crypto/x509` looks for them: Debian,
Ubuntu and Alpine; Fedora and RHEL; OpenSUSE; OpenELEC; CentOS and RHEL 7 and Amazon Linux. Then
Homebrew's bundle on macOS, before `/etc/ssl/cert.pem`, which macOS and the BSDs have but which
macOS does not keep up to date with its keychain: on GitHub's macOS runners it lacks the root
example.com chains to. The OpenSSL that Lean ships was built to look in none of them. -/
def systemFiles : List System.FilePath :=
  ["/etc/ssl/certs/ca-certificates.crt", "/etc/pki/tls/certs/ca-bundle.crt",
    "/etc/ssl/ca-bundle.pem", "/etc/pki/tls/cacert.pem",
    "/etc/pki/ca-trust/extracted/pem/tls-ca-bundle.pem",
    "/opt/homebrew/etc/ca-certificates/cert.pem", "/usr/local/etc/ca-certificates/cert.pem",
    "/etc/ssl/cert.pem"]

/-- The file of trusted certificates `trust` names. -/
def Trust.path : Trust → IO System.FilePath
  | .file path => pure path
  | .system => do
    if let some named ← IO.getEnv "SSL_CERT_FILE" then
      unless named.isEmpty do return named
    if System.Platform.isWindows then return ""
    for path in systemFiles do
      if ← path.pathExists then return path
    throw (.userError "tls: no file of trusted certificates in any of the usual places")

/-- POSIX `stat(2)` file mode (`st_mode`, following symlinks); `none` on Windows or when `stat`
fails or `path` contains an embedded NUL byte. -/
@[extern "lanes_file_mode"]
opaque fileMode (path : @& String) : IO (Option UInt32)

opaque SessionImpl : NonemptyType

def Session : Type := SessionImpl.type

instance : Nonempty Session := SessionImpl.property

opaque TrustedImpl : NonemptyType

/-- The certificates of a `Trust`, read once and shared by the client sessions started from
them, on any thread. -/
def Trusted : Type := TrustedImpl.type

instance : Nonempty Trusted := TrustedImpl.property

@[extern "lanes_tls_trusted"]
private opaque trusted (path : @& String) : IO Trusted

@[extern "lanes_tls_file_stamp"]
private opaque fileStamp (path : @& String) : IO (Option ByteArray)

/-- Whether two `Trusted` handles share the same cached OpenSSL context. -/
@[extern "lanes_tls_trusted_same"]
opaque Trusted.same (a b : @& Trusted) : IO Bool

private def trustCacheMax : Nat := 32

private structure TrustEntry where
  stamp : ByteArray
  trusted : Trusted
  used : Nat
  deriving Nonempty

private structure TrustCache where
  entries : Std.HashMap String TrustEntry := {}
  clock : Nat := 0
  deriving Inhabited

private initialize trustCache : Std.Mutex TrustCache ← Std.Mutex.new {}

private def evictOldest (entries : Std.HashMap String TrustEntry) : Std.HashMap String TrustEntry :=
  let victim := entries.fold (init := (none : Option (String × Nat))) fun best k e =>
    match best with
    | none => some (k, e.used)
    | some (_, oldest) => if e.used < oldest then some (k, e.used) else best
  match victim with
  | none => entries
  | some (k, _) => entries.erase k

/-- Read the certificates `trust` names, reusing the cached context when the trust store file has
not changed. It throws, with OpenSSL's reason, when there is no such file or it holds no
certificate. -/
@[no_expose]
def Trusted.load (trust : Trust) : IO Trusted := do
  let path := (← trust.path).toString
  let stamp? ← fileStamp path
  match stamp? with
  | none =>
    trustCache.atomically do
      modify fun c => { c with entries := c.entries.erase path }
    trusted path
  | some stamp =>
    let hit? ← trustCache.atomically do
      let c ← get
      match c.entries.get? path with
      | some e =>
        if e.stamp == stamp then
          let next := c.clock + 1
          set ({ entries := c.entries.insert path { e with used := next }, clock := next } : TrustCache)
          return some e.trusted
        else
          set ({ c with entries := c.entries.erase path } : TrustCache)
          return none
      | none => return none
    match hit? with
    | some t => return t
    | none =>
      let fresh ← trusted path
      trustCache.atomically do
        let c ← get
        let next := c.clock + 1
        match c.entries.get? path with
        | some e =>
          if e.stamp == stamp then
            set ({ entries := c.entries.insert path { e with used := next }, clock := next } : TrustCache)
            return e.trusted
          else
            set ({ entries := c.entries.insert path { stamp, trusted := fresh, used := next }, clock := next } : TrustCache)
            return fresh
        | none =>
          let entries := if c.entries.size ≥ trustCacheMax then evictOldest c.entries else c.entries
          set ({ entries := entries.insert path { stamp, trusted := fresh, used := next }, clock := next } : TrustCache)
          return fresh

@[extern "lanes_tls_new"]
private opaque new (trusted : @& Trusted) (host : @& String) (ip check : Bool) (alpn : @& ByteArray) :
    IO Session

/-- ALPN protocols as TLS sends them, each after its length in a byte; none if one is empty or
longer than 255 bytes. -/
def alpnWire (protocols : List String) : Option ByteArray :=
  protocols.foldlM (init := ByteArray.empty) fun acc p =>
    let bytes := p.toUTF8
    if bytes.size = 0 ∨ 255 < bytes.size then none else some (acc.push bytes.size.toUInt8 ++ bytes)

/-- Whether `host` is an IPv4 or IPv6 address: its certificate is checked for the address, and it
is sent as no SNI, which RFC 6066 allows only for a name. -/
def isAddress (host : String) : Bool :=
  (Ip.parse host).isSome

/-- A session with the server `host` whose certificate must chain to `trusted`, and be for
`host` unless `chainOnly`, as `Session.start` and `Session.startChain` say. It reads no file. -/
@[no_expose]
def Session.startTrusted (trusted : Trusted) (host : String) (alpn : List String := [])
    (chainOnly : Bool := false) : IO Session := do
  let some protocols := alpnWire alpn | throw (.userError "tls: an ALPN protocol is empty or too long")
  new trusted host (isAddress host) (!chainOnly) protocols

@[no_expose]
private def begin (trust : Trust) (host : String) (check : Bool) (alpn : List String) : IO Session := do
  Session.startTrusted (← Trusted.load trust) host alpn (!check)

/-- A session with the server `host`, a name or an IP address, whose certificate must chain to
`trust` and be for `host`, offering the ALPN protocols `alpn`. A name is also sent as SNI. -/
@[no_expose]
def Session.start (trust : Trust) (host : String) (alpn : List String := []) : IO Session :=
  begin trust host true alpn

/-- A session whose certificate must chain to `trust`, for whatever name: what PostgreSQL calls
`require` (and libpq `verify-ca`). Anyone with a certificate from an authority of `trust` can
answer, so `trust` should hold only the server's own authority. A name is sent as SNI. -/
@[no_expose]
def Session.startChain (trust : Trust) (host : String) (alpn : List String := []) : IO Session :=
  begin trust host false alpn

opaque IdentityImpl : NonemptyType

/-- A server's certificate chain and private key, read once and shared by its sessions. A
session keeps the identity it began with, so one loaded later serves only later sessions. -/
def Identity : Type := IdentityImpl.type

instance : Nonempty Identity := IdentityImpl.property

@[extern "lanes_tls_identity"]
private opaque identity (chain key : @& String) : IO Identity

/-- The identity of the PEM files `chain`, the server's certificate first and then the
intermediates, and `key`, its private key, unencrypted. It throws, with OpenSSL's reason, when a
file is missing or unreadable or the key is not the certificate's. -/
@[no_expose]
def Identity.load (chain key : System.FilePath) : IO Identity :=
  identity chain.toString key.toString

/-- A session with a client, presenting `identity`. Its handshake is done by the first reads. -/
@[extern "lanes_tls_accept"]
opaque Session.accept (identity : @& Identity) : IO Session

/-- The server's certificate, as DER; empty before the handshake. -/
@[extern "lanes_tls_peer"]
opaque Session.peer (s : @& Session) : IO ByteArray

/-- The ALPN protocol the server chose; empty if none. -/
@[extern "lanes_tls_alpn"]
opaque Session.alpn (s : @& Session) : IO ByteArray

/-- Bytes that arrived from the peer. -/
@[extern "lanes_tls_feed"]
opaque Session.feed (s : @& Session) (bytes : @& ByteArray) : IO Unit

/-- Every byte to send to the peer that has not been taken. -/
@[extern "lanes_tls_take"]
opaque Session.take (s : @& Session) : IO ByteArray

/-- Whether the handshake is done; it is not while it waits for bytes. It throws, with OpenSSL's
reason, when the server cannot be trusted or the handshake fails. -/
@[extern "lanes_tls_handshake"]
opaque Session.handshake (s : @& Session) : IO Bool

/-- Bytes to send, after the handshake. -/
@[extern "lanes_tls_write"]
opaque Session.write (s : @& Session) (bytes : @& ByteArray) : IO Unit

/-- At most `max` bytes the peer sent, decrypted: none while more must arrive. A server's
session does its handshake here, and throws if it fails. -/
@[extern "lanes_tls_read"]
opaque Session.read (s : @& Session) (max : UInt32) : IO ByteArray

/-- Whether the peer said it closes (`close_notify`), so that what it sent is all of it. The
end of the connection without it may be an attacker's. -/
@[extern "lanes_tls_closed"]
opaque Session.closed (s : @& Session) : IO Bool

/-- Say this side closes, in what `take` gives next. -/
@[extern "lanes_tls_shutdown"]
opaque Session.shutdown (s : @& Session) : IO Unit

/-- Everything that can be decrypted now. -/
def Session.readAll (s : Session) : IO ByteArray := do
  let mut all := ByteArray.empty
  repeat
    let piece ← s.read 16384
    if piece.isEmpty then break
    all := all ++ piece
  return all

end Lanes.Tls
