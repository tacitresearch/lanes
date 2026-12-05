/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Net.Tls

/-!
# Redis TLS mode and defaults

Plaintext is used by default only for loopback targets (`127.0.0.0/8`, `::1`, `localhost`);
remote hosts default to TLS verified against the system trust store (`TlsMode.default`).
-/

@[expose] public section

namespace Lanes.Redis

/-- TLS policy for connecting to a Redis/Valkey server. -/
inductive TlsMode where
  /-- Plaintext for loopback hosts (`127.0.0.0/8`, `::1`, `localhost`), TLS with `.system` CA for
  remote hosts. -/
  | default
  /-- Always use TLS verified against `trust` (even on loopback). -/
  | require (trust : Tls.Trust := .system)
  /-- Explicit plaintext (even on remote hosts). -/
  | disable
  deriving DecidableEq, Repr, Hashable

namespace TlsMode

/-- The TLS trust store to use for `host`, or `none` for plaintext. -/
def trustFor (mode : TlsMode) (host : String) : Option Tls.Trust :=
  match mode with
  | .default => if (Net.Address.of host).loopback then none else some .system
  | .require trust => some trust
  | .disable => none

theorem trustFor_default_loopback {host : String} (h : (Net.Address.of host).loopback = true) :
    TlsMode.default.trustFor host = none := by
  simp [trustFor, h]

theorem trustFor_default_remote {host : String} (h : (Net.Address.of host).loopback = false) :
    TlsMode.default.trustFor host = some .system := by
  simp [trustFor, h]

theorem trustFor_default_none {host : String} (h : TlsMode.default.trustFor host = none) :
    (Net.Address.of host).loopback = true := by
  unfold trustFor at h
  cases hl : (Net.Address.of host).loopback
  · simp [hl] at h
  · rfl

theorem trustFor_require (trust : Tls.Trust) (host : String) :
    (TlsMode.require trust).trustFor host = some trust := rfl

theorem trustFor_disable (host : String) :
    TlsMode.disable.trustFor host = none := rfl

end TlsMode

end Lanes.Redis
