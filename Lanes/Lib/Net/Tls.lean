/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Net.Ip

/-! Pure TLS configuration types (`Trust`) and wire helpers (`alpnWire`, `isAddress`). -/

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

end Lanes.Tls
